import CellularAutomata.proofs.uniform_local.packing.sizes
import CellularAutomata.proofs.advice_theory.chunks.indexed.rows
import CellularAutomata.proofs.advice_theory.chunks.narrow

/-!
# Reassembling an entire suffix from rectangular probes

The last `L+k` positions cannot contain data marks: they are used
by gates. Read those positions by individual tests, sharing the
unmarked prefix. The square of this short tail is paid by the job.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

open Indexed Rectangle

variable {β : Type} [Alphabet β]

structure Kit (β : Type) [Alphabet β] where
  T : Reader (Label β) β
  C : Tests β
  spot : CArtTransducer Bool β
  D : ℕ
  a : ℕ
  cutoff : ℕ

namespace Kit

variable (P : Kit β)

def direct (n p : ℕ) :=
  P.spot.trace (List.replicate p false ++ List.replicate (n-p) true) (n-1)

noncomputable def pick (entries : Finset (Word Bool × Word β)) (ds : Word Bool) :=
  ((entries.toList.find? fun a => decide (a.1 = ds)).map Prod.snd).getD []

noncomputable def packet (H : ℕ) (r : Rectangle) (z : Fin 12) :=
  pick (r.collect P.T P.D H (epoch r.L) z P.C)

def containing (r : Rectangle) (p : ℕ) : Fin 11 :=
  ⟨min 10 ((p-(r.n-r.d))/(12*r.width)),by omega⟩

def unpack (r : Rectangle) (p : ℕ) (get : Fin 12 → Word Bool → Word β) :=
  let u := r.stop-1-p
  let z : Fin 12 := ⟨u%12,by omega⟩
  let q := u/12
  let m := 2^r.k
  let v := get z (digits r.k (q%m))
  v[q/m]?.getD default

noncomputable def lookup (H : ℕ) (r : Rectangle) (p : ℕ) := unpack r p (P.packet H r)

noncomputable def read (H n d p : ℕ) :=
  let r := shape P.a n d
  if P.cutoff ≤ d ∧ p < r.stem then P.lookup H (r.slice (containing r p)) p
  else P.direct n p

noncomputable def suffix (H n d : ℕ) :=
  (List.range' (n-d) d).map (P.read H n d)

structure Correct (A : Advice Unit β) : Prop where
  single : ∀ n p, p < n → P.direct n p = (answer A n)[p]?.getD default
  packets : Exact P.T P.D P.C A
  sizes : ∀ H n d, H ≤ n → n ≤ 2*H → P.cutoff ≤ d → d ≤ n →
    (shape P.a n d).Sized P.T P.D H

private theorem spot_exists (A : Advice Unit β) (cl : A.rt_closed) :
    ∃ C : CArtTransducer Bool β, ∀ n p, p < n →
      C.trace (List.replicate p false ++ List.replicate (n-p) true) (n-1) =
        (answer A n)[p]?.getD default := by
  have letters := (Row.of_closed cl).lift (fun _ : Bool => ())
  have one := (letters.get (Qty.marks (!·))).map (·.getD default)
  obtain ⟨C,ok⟩ := Chunks.trace_of_tests _ one
  refine ⟨C,fun n p lt => ?_⟩
  have test := ok (List.replicate p false ++ List.replicate (n-p) true)
  simpa [List.map_const',List.countP_replicate,Nat.add_sub_of_le lt.le,answer] using test

theorem exists_correct (A : Advice Unit β) (h : A.IsUniformlyLocallySimulatable) :
    ∃ (P : Kit β) (K : ℕ), P.Correct A ∧ Budget P.T P.D P.C K := by
  obtain ⟨T,D,K,C,_,_,good,bill⟩ := recovery A h
  obtain ⟨a,N,fit⟩ := sizes T D
  obtain ⟨S,spot⟩ := spot_exists A h.toRtClosed
  exact ⟨⟨T,C,S,D,a,N⟩,K,⟨spot,good,fit⟩,bill⟩

variable {P} {A : Advice Unit β} {r : Rectangle} {n d p H : ℕ}

private theorem contains (ok : r.Sized P.T P.D H)
    (lo : r.n-r.d ≤ p) (hi : p < r.stem) :
    let s := r.slice (containing r p)
    p < s.stop ∧ s.stop ≤ p+12*s.width := by
  have u := ok.upper
  have l := ok.lower
  have pos : 0 < 12*r.width := by omega
  have lim : p < r.n := hi.trans_le (Nat.sub_le ..)
  let q := (p-(r.n-r.d))/(12*r.width)
  have small : q < 11 := by
    unfold q
    rw [Nat.div_lt_iff_lt_mul pos]
    omega
  have floor : 12*r.width*q ≤ p-(r.n-r.d) := Nat.mul_div_le ..
  have ceil : p-(r.n-r.d) < (q+1)*(12*r.width) := (Nat.div_lt_iff_lt_mul pos).mp
    (show q < q+1 by omega)
  rw [Nat.mul_comm (q+1),Nat.mul_succ] at ceil
  change p < min r.stem (r.n-r.d+12*r.width*(min 10 q+1)) ∧
    min r.stem (r.n-r.d+12*r.width*(min 10 q+1)) ≤ p+12*r.width
  rw [min_eq_right (by omega : q ≤ 10),Nat.mul_succ]
  omega

private theorem fetch (h : P.Correct A) (ok : r.Valid) (z : Fin 12)
    {ds : Word Bool} (len : ds.length = r.k) :
    P.packet H r z ds = expected A r z ds := by
  let l := (r.collect P.T P.D H (epoch r.L) z P.C).toList
  have mem (v : Word β) : (ds,v) ∈ l ↔ v = expected A r z ds := by
    rw [Finset.mem_toList,h.packets r ok, and_iff_right len]
  change ((l.find? fun a => decide (a.1 = ds)).map Prod.snd).getD [] = _
  cases found : l.find? (fun a => decide (a.1 = ds)) with
  | none => exact False.elim (by
      have := List.find?_eq_none.mp found _ ((mem _).mpr rfl)
      simp at this)
  | some a =>
    have hit := List.find?_some found
    have eq : a.1 = ds := of_decide_eq_true hit
    exact (mem a.2).mp (eq ▸ List.mem_of_find?_eq_some found)

private theorem decoded (h : P.Correct A) (ok : r.Valid)
    (lo : p < r.stop) (hi : r.stop ≤ p+12*r.width) :
    P.lookup H r p = (answer A r.n)[p]?.getD default := by
  let u := r.stop-1-p
  let z : Fin 12 := ⟨u%12,by omega⟩
  let q := u/12
  let m := 2^r.k
  have pos : 0 < m := by unfold m; positivity
  have inside : q/m < r.L := by
    rw [Nat.div_lt_iff_lt_mul pos,Nat.mul_comm]
    change (r.stop-1-p)/12 < r.width
    omega
  have loc : r.place z q = p := by unfold place z q u; simp only; omega
  let ds := digits r.k (q%m)
  have addr : number ds + 2^r.k*(q/m) = q := by
    rw [number_digits (Nat.mod_lt q pos)]
    exact Nat.mod_add_div ..
  change (P.packet H r z ds)[q/m]?.getD default = _
  rw [fetch h ok z (digits_length ..),List.getElem?_eq_getElem (by rwa [expected_length]),
    letter A r z ds inside,addr,value,loc]
  rfl

theorem Correct.suffix (h : P.Correct A) (lo : H ≤ n) (hi : n ≤ 2*H) (le : d ≤ n) :
    P.suffix H n d = (answer A n).drop (n-d) := by
  apply List.ext_getElem (by simp [Kit.suffix]; omega)
  intro i _ inside
  simp only [Kit.suffix,List.getElem_map,List.getElem_range',one_mul,List.getElem_drop]
  rw [List.length_drop,answer_length] at inside
  let p := n-d+i
  have lt : p < n := by unfold p; omega
  suffices P.read H n d p = (answer A n)[p]?.getD default by
    rw [this,List.getElem?_eq_getElem (by rw [answer_length]; exact lt)]
    rfl
  unfold read
  dsimp only
  split
  next active =>
    have ok := h.sizes H n d lo hi active.1 le
    have cover := contains (P := P) ok (p := p) (Nat.le_add_right ..) active.2
    exact decoded h (ok.ready _).valid cover.1 cover.2
  exact h.single _ _ lt

end Kit
end CellularAutomata.UniformLocal.Pace.Packing
