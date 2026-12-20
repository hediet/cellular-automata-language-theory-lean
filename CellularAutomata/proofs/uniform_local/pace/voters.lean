import CellularAutomata.proofs.uniform_local.pace.frame
import CellularAutomata.proofs.uniform_local.pace.history
import CellularAutomata.proofs.uniform_local.pace.retime

/-!
# A cut of an actual table, counted by physical addresses

Work on the two frames immediately before `a`. For each offset start
the target ray at column `k`, then try all `L` earlier columns. Missing
the cut costs either a distinct base before it, or `L` distinct bases
after it. A hit can be read back as an intact history in a fixed table.
-/

namespace CellularAutomata.UniformLocal.Pace.Frame

open Diagonal

variable {α β : Type} [Alphabet α] [Alphabet β]
    {T U : Table (Option α) (Option β)} {a k m L : ℕ}

def early (T : Table (Option α) (Option β)) (part : Finset (Word α)) :=
  part.biUnion fun v => page T v (v.length-1)

theorem early_size (part : Finset (Word α)) (pos : 0 < k)
    (short : ∀ v ∈ part, v.length ≤ k) :
    (early T part).card ≤ part.card * (k*2*width T) :=
  Finset.card_biUnion_le_card_mul _ _ _ fun v hv => page_size T v (by have := short v hv;omega)

private def ray (y : Word β) (j u : ℕ) (wide : 2*j+1 ≤ u) (le : u ≤ y.length) :=
  Ray.family (fun _ : Unit => y) (fun _ => j) (fun _ => u)
    (fun _ _ _ => Subsingleton.elim ..) (fun _ => by omega) (fun _ => le)

omit [Alphabet α] in
private theorem reached {v w : Word α} {y : Word β} {j u : ℕ}
    (pre : v <+: w) (sub : a ≤ v.length) (part : Finset (Word α))
    (all : ∀ r < a, w.take (r+1) ∈ part)
    (top : ∃ t p, t + p.natAbs < w.length ∧
      ∃ i, ((T.run w t p).2 i).close = root y)
    (wide : 2*j+1 ≤ u) (lo : u ≤ k) (le : k ≤ y.length)
    (left : Ray.base y j k ∉ early T part)
    (right : Ray.base y j u ∉ after T w a) :
    ∃ z ∈ rim T v a, Ray.From y j u z ∧ ¬Ray.From y j k z := by
  let near := ray y j k (by omega) le
  let far := ray y j u wide (by omega)
  have forbidden {t p i} (lt : frame t p < a)
      (on : Ray.From y j k ((T.run w t p).2 i).close) : False := by
    obtain ⟨r,hr,mem⟩ := paid T (ray y j k (by omega) le) () lt on
    have len : (w.take (r+1)).length = r+1 :=
      List.length_take_of_le (by have := pre.length_le;omega)
    exact left (Finset.mem_biUnion.mpr ⟨_,all r hr,by rw [len,Nat.add_sub_cancel];exact mem⟩)
  obtain ⟨t,p,bound,i,eq⟩ := top
  have inside := (frame_bounds t p).1.trans_lt bound
  have late : a ≤ frame t p := le_of_not_gt fun lt =>
    forbidden (i := i) lt (by rw [eq];exact near.starts ())
  obtain ⟨z,hz,on⟩ := (cut T far () pre sub inside
    (by omega) (j := i) (by rw [eq];exact far.starts ())).resolve_left right
  refine ⟨z,hz,on,?_⟩
  obtain ⟨s,q,h,lt,_,rfl⟩ := (mem_rim T).mp hz
  rw [← run_before T pre (lt.trans_le sub)]
  exact forbidden lt

abbrev Address (T : Table (Option α) (Option β)) := Bool × Bool × T.Slot

def point (a t : ℕ) (b c : Bool) : ℤ :=
  let x : ℤ := ↑a-1-t-(if b then 0 else 1)
  if c then x else -1-x

def read (T : Table (Option α) (Option β)) (v : Word α) (a t : ℕ) (d : Address T) :=
  History.output T v.length (History.line T v t (point a t d.1 d.2.1) d.2.2)

def Restores (T U : Table (Option α) (Option β)) (f : T.Slot → U.Slot) :=
  ∀ w t p i h v, Holds T w t p i h v → 2*v.length ≤ 3*h+2 → Stored U w t p (f i) v

private theorem address {v : Word α} {y : Word β} {j u : ℕ} {z : Term (Option β)}
    {f : T.Slot → U.Slot} (restore : Restores T U f)
    (sub : a < v.length) (wide : 3*j+1 ≤ u) (le : k ≤ y.length)
    (member : z ∈ rim T v a) (on : Ray.From y j u z) (off : ¬Ray.From y j k z) :
    ∃ (t : ℕ) (d : Address U) (i : T.Slot), t < v.length ∧ d.2.2 = f i ∧
      ((T.run v t (point a t d.1 d.2.1)).2 i).close = z ∧
      read U v a t d = z.payload := by
  obtain ⟨t,p,i,lt,gap,rfl⟩ := (mem_rim T).mp member
  obtain ⟨e,lower,_,eq⟩ := on
  have upper : e < k-1-j := by
    exact lt_of_not_ge (fun ge => off ⟨e,ge,by omega,eq⟩)
  let b := decide (frame t p+1 = a)
  let c := decide (0 ≤ p)
  have index : point a t b c = p := by
    simp only [point,b,c,decide_eq_true_eq,frame]
    unfold frame at lt gap
    split_ifs <;> omega
  refine ⟨t,(b,c,f i),i,by unfold frame at lt;omega,rfl,by rw [index],?_⟩
  have inside := (frame_bounds t p).2.trans_lt (show frame t p+1 < v.length by omega)
  have hit := restore v t p i e (y.take (e+j+1)) eq (by rw [List.length_take];omega)
  simp only [read,index]
  rw [(History.spells U inside hit).2 _ (by omega),eq,(Ray.decode (by omega) (by omega)).1]

private def missed (T : Table (Option α) (Option β)) (w : Word α) (a k m L : ℕ)
    (y : Word β) :=
  Finset.univ.filter fun j : Fin (4*m) =>
    ∀ r : Fin L, Ray.base y j (k-L+r.val) ∈ after T w a

private theorem late_size (w : Word α) (y : Word β) (wide : 12*m+L ≤ k)
    (le : k ≤ y.length) (pos : 0 < L)
    (cost : (w.length-a)*(w.length*2*width T) ≤ m*L) :
    (missed T w a k m L y).card ≤ m := by
  let col (r : Fin L) := k-L+r.val
  let code (z : Fin (4*m) × Fin L) := Ray.base y z.1 (col z.2)
  have inj : Function.Injective code := by
    rintro ⟨i,r⟩ ⟨j,s⟩ eq
    have x := Ray.decode_base (y := y) (show 2*i.val+1 ≤ col r by unfold col;omega)
      (by unfold col;omega)
    have z := Ray.decode_base (y := y) (show 2*j.val+1 ≤ col s by unfold col;omega)
      (by unfold col;omega)
    change Ray.base y i.val (col r) = Ray.base y j.val (col s) at eq
    rw [eq] at x
    have cols := x.2.1.symm.trans z.2.1
    exact Prod.ext (Fin.ext (x.2.2.symm.trans z.2.2)) (Fin.ext (Nat.add_left_cancel cols))
  have sub : ((missed T w a k m L y ×ˢ Finset.univ).image code) ⊆ after T w a := by
    intro x hx
    obtain ⟨⟨i,r⟩,mem,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp (Finset.mem_product.mp mem).1).2 r
  have bound := (Finset.card_le_card sub).trans ((after_size T w a).trans cost)
  rw [Finset.card_image_of_injective _ inj,Finset.card_product,Finset.card_univ,
    Fintype.card_fin] at bound
  exact Nat.le_of_mul_le_mul_right bound pos

def supports (U : Table (Option α) (Option β)) (v : Word α) (a r : ℕ) (y : Word β) :=
  (Finset.range v.length).filter fun t => ∃ d : Address U,
    r ≤ (read U v a t d).length ∧ read U v a t d <+: y

def predicted (y : Word β) (k m : ℕ) (pool : Finset (Term (Option β))) :=
  Finset.univ.filter fun j : Fin (4*m) => Ray.base y j k ∈ pool

theorem mass {v w : Word α} {y : Word β} {f : T.Slot → U.Slot}
    (injF : Function.Injective f) (restore : Restores T U f) (pre : v <+: w) (sub : a < v.length)
    (part : Finset (Word α)) (all : ∀ r < a, w.take (r+1) ∈ part)
    (top : ∃ t p, t + p.natAbs < w.length ∧
      ∃ i, ((T.run w t p).2 i).close = root y)
    (wide : 12*m+L ≤ k) (le : k ≤ y.length) (pos : 0 < L)
    (cost : (w.length-a)*(w.length*2*width T) ≤ m*L) :
    4*m ≤ (predicted y k m (early T part)).card + m +
      (supports U v a (k-L) y).card * Fintype.card (Address U) := by
  classical
  let bad := predicted y k m (early T part)
  let out := bad ∪ missed T w a k m L y
  let good := Finset.univ \ out
  have hit (j : ↥good) : ∃ t ∈ supports U v a (k-L) y, ∃ d : Address U, ∃ i,
      d.2.2 = f i ∧
      let z := ((T.run v t (point a t d.1 d.2.1)).2 i).close
      z.payload.length-1-z.height = j.val.val := by
    obtain ⟨left,right⟩ := not_or.mp (mt Finset.mem_union.mpr (Finset.mem_sdiff.mp j.property).2)
    simp only [bad,predicted,missed,Finset.mem_filter,Finset.mem_univ,true_and] at left right
    obtain ⟨r,no⟩ := not_forall.mp right
    have hj := j.val.isLt
    obtain ⟨z,mem,on,off⟩ := reached pre sub.le part all top
      (by omega : 2*j.val.val+1 ≤ k-L+r.val) (by omega) le left no
    obtain ⟨t,d,i,lt,key,eq,read⟩ := address restore sub (by omega) le mem on off
    obtain ⟨len,_,same,off⟩ := Ray.segment (by omega) le on off
    exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,d,by rw [read];omega,
      by rw [read,same];exact List.take_prefix ..⟩,d,i,key,by rw [eq];exact off⟩
  choose t ht d i slot key using hit
  let index (j : ↥good) := ((⟨t j,ht j⟩ : ↥(supports U v a (k-L) y)),d j)
  have inj : Function.Injective index := by
    intro x z eq
    have td : t x = t z := congrArg (fun a => a.1.val) eq
    have dd : d x = d z := congrArg Prod.snd eq
    have islot : i x = i z := injF (by rw [← slot x,← slot z,dd])
    apply Subtype.ext
    apply Fin.ext
    rw [← key x,← key z,td,dd,islot]
  have count := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at count
  have size := (Finset.card_union_le bad (missed T w a k m L y)).trans
    (Nat.add_le_add_left (late_size w y wide le pos cost) _)
  have total : good.card + out.card = 4*m := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  change 4*m ≤ bad.card + m + _
  unfold out at total
  omega

end CellularAutomata.UniformLocal.Pace.Frame
