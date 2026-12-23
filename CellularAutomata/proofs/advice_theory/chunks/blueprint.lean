import CellularAutomata.proofs.advice_theory.chunks.fees
import CellularAutomata.proofs.advice_theory.chunks.interior
import CellularAutomata.proofs.advice_theory.chunks.order

/-!
# Instantiating the printer on ledger records

Raise the cutoff once for the motor. Use `n-G` as the mesh scale at
deadline `n`, so that the receiver can start from the actual prefix
without a band boundary or a supplied absolute date.
-/

namespace CellularAutomata.Advice.Unary

open UniformLocal.Pace.Packing Rectangle

variable {β I : Type} [Alphabet β] [Alphabet I] {T : Reader (Label β) β} {D a c : ℕ}
    {A : Advice Unit β} {e : Edges I β} {P : ℕ → Prop} [DecidablePred P]

structure Blueprint (T : Reader (Label β) β) (D a c : ℕ) : Prop where
  size : ∀ n d, c ≤ d → d ≤ n → let r := shape a n d; r.Sized T D (n-r.G)
  high : ∀ d, c ≤ d → 6 ≤ level a d

namespace Blueprint

theorem choose (T : Reader (Label β) β) (D : ℕ) : ∃ a c, Blueprint T D a c := by
  obtain ⟨a,N,ok⟩ := sizes T D
  refine ⟨a,max N (tower a (2^6)),?_,?_⟩
  · intro n d big le
    have low := (le_max_left ..).trans big
    have valid := ((ok n n d le_rfl (by omega) low le).ready 0).valid
    have short : 32*((shape a n d).L+(shape a n d).k+1) ≤ d := valid.tail
    have group : (shape a n d).G ≤ (shape a n d).L := valid.group.2
    exact ok _ _ _ (Nat.sub_le ..) (by omega) low le
  intro d big
  exact Nat.le_log_of_pow_le (by decide) ((logs_tower a (2^6)).symm.le.trans
    (logs_mono a ((le_max_right ..).trans big)))

def slab (a : ℕ) (d : ℕ → ℕ) (i : Fin 11) (n : ℕ) := (shape a n (d n)).slice i

def reach (r : Rectangle) (j : ℕ) := min (r.d-(r.L+r.k)) (12*r.width*j)

theorem offset {r : Rectangle} (le : r.d ≤ r.n) (i : Fin 11) :
    (r.slice i).stop-(r.n-r.d) = reach r (i.val+1) := by
  simp only [slice,stem,reach]; omega

private theorem levels {X : Type} {J : ℕ → List X} {d : X → ℕ} (m : Meter J d) (a : ℕ) :
    Meter J fun x => level a (d x) := by
  apply Meter.log
  unfold logs
  induction a with
  | zero => exact m
  | succ a ih => simp only [Function.iterate_succ_apply']; exact ih.log

theorem sheet (u : Blueprint T D a c) (plan : e.Ledger) (i : Fin 11)
    (sel : Selected P) (big : ∀ t : Subtype P, c ≤ e.lengths (t.val+1)) :
    Sheet (jobs P) (fun t => slab a e.lengths i (t.val+1)) T D a := by
  let r (t : Subtype P) := shape a (t.val+1) (e.lengths (t.val+1))
  have ok (t) : (r t).Sized T D ((r t).n-(r t).G) := u.size _ _ (big t) (plan.bound _)
  have valid (t) := ((ok t).ready i).valid
  have d : Meter (jobs P) fun t => (r t).d := sel.meter plan.sizes
  have l := levels d a
  have k : Meter (jobs P) fun t => (r t).k := d.log.sub ((d.const 6).add l)
  have L : Meter (jobs P) fun t => (r t).L := l.pow d fun t => by
    have : 32*((r t).L+(r t).k+1) ≤ (r t).d := (valid t).tail
    change (r t).L ≤ (r t).d+1
    omega
  have power := k.pow d fun t => (dimensions (valid t)).2.2.trans (Nat.le_succ _)
  have width : Meter (jobs P) fun t => (r t).width :=
    power.mul L (d.fits.mono fun t => by
      change (r t).width ≤ (r t).d
      have := (ok t).lower; omega)
  refine ⟨fun t => (ok t).ready i,fun t => ⟨_,u.high _ (big t),rfl,rfl⟩,
    d,k,l.scale 2,L,?_,(d.fits.mul (24+3*a)).mono fun t => (layout_bound (ok t)).2,
    fun _ _ mem => Selected.bound mem⟩
  refine ((d.sub (L.add k)).min ((width.scale 12).scale (i.val+1))).units.congr fun t => ?_
  change _ = List.replicate (((r t).slice i).stop-((r t).n-(r t).d)) ()
  rw [offset (r := r t) (plan.bound _),reach,Nat.mul_comm (12*(r t).width)]

private theorem calendar : Items series fun t => (⟨(t+1)%12,by omega⟩ : Fin 12) := by
  let v (t _ : ℕ) : Fin 12 := ⟨(t+1)%12,by omega⟩
  have clk : Clock v := by
    refine ⟨.const _,((From.input _ v).map fun z => (⟨(z.val+1)%12,by omega⟩ : Fin 12)).congr ?_⟩
    exact fun _ _ => Fin.ext (Nat.mod_add_mod ..)
  exact clk.items (From.input _ v)

theorem print (u : Blueprint T D a c) (plan : e.Ledger) (i : Fin 11) (cl : A.rt_closed)
    (cover : T.Covers (lifted A).retainInput) (cost : UniformLocal.Pace.Bounds T D) :
    Frames (jobs (fun t => c ≤ e.lengths (t+1))) fun t =>
      strip A (slab a e.lengths i (t.val+1)) := by
  let large (t : ℕ) := c ≤ e.lengths (t+1)
  let r := slab a e.lengths i
  have active : Selected large := Selected.cutoff plan.sizes c
  have h := u.sheet plan i active (fun t => t.property)
  have dates : Items (jobs large) fun t => (⟨(r (t.val+1)).n%12,by omega⟩ : Fin 12) :=
    (active.restrict calendar.frame).single
  apply Frames.strip (r := fun t : Subtype large => r (t.val+1))
  intro z
  let f (t : ℕ) := (r (t+1)).lane z
  let g (t : ℕ) := laneData A z (r (t+1))
  have field : Items (jobs large) fun t => f t.val := Items.lane h.valid h.d h.k h.L h.offset dates z
  suffices Frames series (fun t => if large t then g t else []) from
    (active.restrict this).congr fun t => ite_eq_left t.property
  refine active.assemble f g fun w => ?_
  have sel := active.splitBy (f := f) field w
  have s := u.sheet plan i sel (fun t => t.property.1)
  have j : Assigned e (fun t : Subtype (fun t => large t ∧ f t = w) => r (t.val+1)) :=
    ⟨sel,plan,fun _ => rfl,fun _ => rfl⟩
  exact ⟨sel,s.ordered (j.packets s z w (fun t => t.property.2) cl cover cost
    (s.charges (r := r) (fun _ => rfl) cost A))⟩

end Blueprint
end CellularAutomata.Advice.Unary
