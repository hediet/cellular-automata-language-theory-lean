import CellularAutomata.proofs.uniform_local.pace.anchor
import CellularAutomata.proofs.uniform_local.pace.cuts

/-!
# Timing every cut of one intact computation

Cut a successful history without substituting another reading of the
same word. Its nonempty past really is stored at a register in the last
two frames, or at the original hit. On one causal lift even that hit is
late. Moreover a whole interval of earlier physical times contains high
copies of the *same* past, all within its actual lag of the cut.
-/

namespace CellularAutomata.UniformLocal

open Motion (arrival)

namespace Diagonal.History

variable {α β : Type} [Alphabet α] [Alphabet β] (T : Table (Option α) (Option β))

theorem output_congr {k : ℕ} {a b : Line T} (eq : ∀ j ≤ k, a j = b j) :
    output T k a = output T k b := by
  unfold output blocks
  exact congrArg (List.flatMap unpack) (List.map_congr_left fun i hi => eq _ (List.mem_range.mp hi))

theorem output_take {k n : ℕ} (le : k ≤ n) (a : Line T) :
    output T k a <+: output T n a ∧
      (output T n a).length ≤ (output T k a).length + (2*budget T+1)*(n-k) := by
  have take : (blocks T n a).take k = blocks T k a := by
    simp only [blocks,← List.map_take,List.take_range,min_eq_left le]
  have eq := congrArg (List.flatMap unpack) (List.take_append_drop k (blocks T n a))
  rw [List.flatMap_append,take] at eq
  have h := Chunks.flatMap_length_le unpack (fun x : Chunk T => length_unpack x)
    ((blocks T n a).drop k)
  rw [List.length_drop,blocks_length] at h
  unfold output
  rw [← eq,List.length_append]
  exact ⟨List.prefix_append ..,Nat.add_le_add_left h _⟩

/-- Unlike a cut of an abstract tracked line, the returned register
contains an actual tip, and the history agrees at *all* earlier marks. -/
theorem stored_cut {w : Word α} {t : ℕ} {p : ℤ} {i : T.Slot} {v : Word β}
    (inside : arrival t p < w.length) (hit : Stored T w t p i v) (k : ℕ) :
    let h := line T w t p i
    output T k h = [] ∨
      ∃ s q j, frame s q < k ∧ (frame s q = frame t p ∨ k ≤ frame s q+2) ∧
        Stored T w s q j (output T k h) ∧ ∀ a ≤ k, h a = line T w s q j a := by
  induction t using Nat.strong_induction_on generalizing p i v with
  | ind t ih =>
    intro h
    by_cases before : frame t p < k
    · have result : output T k h = v := (spells T inside hit).2 k before
      exact .inr ⟨t,p,i,before,.inl rfl,by rwa [result],fun _ _ => rfl⟩
    obtain ⟨u,ref,_⟩ := progress T inside hit
    have old (a : ℕ) (lt : a ≤ k) : h a =
        (command T w t p i).1.elim (blank T) (fun x => x.2 a) := by
      rw [show h = line T w t p i from rfl,line,write,ite_eq_right (by simp;omega)]
    cases key : (command T w t p i).1 with
    | none =>
      have eq (a : ℕ) (lt : a ≤ k) : h a = blank T := by rw [old a lt,key];rfl
      exact .inl ((output_congr T (b := fun _ => blank T) eq).trans (output_blank T k))
    | some x =>
      rw [key,Option.elim_some] at ref
      obtain ⟨s,q,j,lt,le,gap,link,prev⟩ := ref
      have eq (a : ℕ) (ha : a ≤ k) : h a = line T w s q j a := by
        rw [old a ha,key,Option.elim_some,link]
      rw [output_congr T eq]
      rcases ih s lt (le.trans_lt inside) prev with silent|⟨l,r,z,early,near,stored,same⟩
      · exact .inl silent
      exact .inr ⟨l,r,z,early,.inr (by omega),stored,fun a ha => (eq a ha).trans (same a ha)⟩

end Diagonal.History

namespace Pace

open Visibility Diagonal Diagonal.History

variable {α β : Type} [Alphabet α] [Alphabet β] {T : Machine α β} {D L : ℕ}

def Spine (T : Machine α β) (D L : ℕ) (v : Word (Input α)) (y : Word (Output α β)) (t : ℕ) :=
  ∀ d, 4*((D+1)*d)+1 ≤ y.length →
    ∃ s q j h, s+d = t ∧ frame s q < v.length ∧ y.length ≤ frame s q+L+2 ∧
      3*y.length ≤ 4*(h+1) ∧ Holds T v s q j h y

def Backed (T : Machine α β) (D L : ℕ) (v : Word (Input α)) (a : Line T) :=
  let k := v.length
  let y := History.output T k a
  y = [] ∨ ∃ t p i, frame t p < k ∧ k ≤ frame t p+L+2 ∧
    Stored T v t p i y ∧ (∀ j ≤ k, a j = line T v t p i j) ∧
    Spine T D L v y t

theorem Anchored.copies {w v : Word (Input α)} (pinned : Anchored T L w)
    (cost : Bounds T D) (pre : v <+: w) {t : ℕ} {p : ℤ} {i : T.Slot}
    {y : Word (Output α β)} (early : frame t p < v.length) (hit : Stored T w t p i y)
    (raw : y.map Prod.fst <+: w) : Spine T D L v y t := by
  intro d small
  obtain ⟨h,head,fits⟩ := hit
  rw [Nat.add_mul,one_mul] at small
  have step : ∃ s q j e, s+d = t ∧ p-d ≤ q ∧ q ≤ p+d ∧ h ≤ e+D*d ∧
      e ≤ h ∧ Holds T w s q j e y := by
    by_cases zero : d = 0
    · subst d;exact ⟨t,p,i,h,by simp,by simp,by simp,by simp,le_rfl,head⟩
    exact descend_right cost head d (by omega)
  obtain ⟨s,q,j,e,time,lo,hi,depth,_,seen⟩ := step
  have inside : frame s q < v.length := by unfold frame at *;omega
  have high : 3*y.length ≤ 4*(e+1) := by omega
  have keep : w.take y.length = y.map Prod.fst := by
    simpa using (List.prefix_iff_eq_take.mp raw).symm
  have enough := pinned _ _ _ _ _ seen high y.length (by simpa using raw.length_le)
    (by rw [keep])
  have := frame_bounds s q
  exact ⟨s,q,j,e,time,inside,by omega,high,by rwa [Holds,← run_before T pre inside]⟩

theorem Anchored.backed {A : Advice α β} {w v : Word (Input α)}
    (pinned : Anchored T L w) (cost : Bounds T D) (pre : v <+: w)
    {t : ℕ} {p : ℤ} {i : T.Slot} (inside : arrival t p < w.length)
    (hit : ((T.run w t p).2 i).close = root ((A.lift Prod.fst).retainInput w)) :
    Backed T D L v (line T w t p i) := by
  let y := (A.lift (Prod.fst : Input α → α)).retainInput w
  have stored : Stored T w t p i y := ⟨y.length-1,hit,by omega⟩
  have late : w.length ≤ frame t p+L+2 := by
    have high : 3*y.length ≤ 4*(y.length-1+1) := by omega
    have raw : y.map Prod.fst = w := Advice.retainInput_fst ..
    have lead := pinned t p i _ y hit high w.length le_rfl (by rw [List.take_length,raw])
    have := frame_bounds t p
    omega
  let a := line T w t p i
  let u := History.output T v.length a
  rcases stored_cut T inside stored v.length with empty|⟨s,q,j,early,near,current,eq⟩
  · exact .inl empty
  have same : Stored T v s q j u := by
    unfold Stored
    rw [← run_before T pre early]
    exact current
  have sub : u <+: y := by
    have read : History.output T w.length a = y :=
      (spells T inside stored).2 _ ((frame_bounds ..).1.trans_lt inside)
    rw [← read]
    exact (output_take T pre.length_le a).1
  have raw := sub.map Prod.fst
  rw [show y.map Prod.fst = w from Advice.retainInput_fst ..] at raw
  have := pre.length_le
  refine .inr ⟨s,q,j,early,by omega,same,?_,pinned.copies cost pre early current raw⟩
  rwa [← History.same T pre early]

/-- One actual history for each word, chosen before the cut. At every
cut its past is a register history on the same lifted prefix, and its
length lies between the linear suffix deadline and a constant lead. -/
theorem trajectory {A : Advice α β} (uniform : A.IsUniformlyLocallySimulatable) :
    ∃ (T : Machine α β) (D L : ℕ) (G : Advice α (Input α)), G.causal ∧
      (∀ w, (G w).map Prod.fst = w) ∧ Bounds T D ∧ (∀ w, Anchored T L (G w)) ∧
      ∀ w, ∃ a : Line T,
        History.output T w.length a = (A.lift Prod.fst).retainInput (G w) ∧
        ∀ p, p <+: w → Backed T D L (G p) a ∧
          let m := (History.output T p.length a).length
          w.length ≤ m+(2*budget T+1)*(w.length-p.length) ∧ m ≤ p.length+L+1 := by
  obtain ⟨P,ok⟩ := uniform (Input α) Prod.fst Bool
  obtain ⟨T,cover⟩ := P.cover ok
  obtain ⟨D,cost⟩ := bounded T
  obtain ⟨L,G,causal,raw,pin⟩ := anchor T
  refine ⟨T,D,L,G,causal,raw,cost,pin,fun w => ?_⟩
  by_cases ne : w = []
  · subst w
    refine ⟨fun _ => blank T,by simp,fun p sub => ?_⟩
    have := sub.length_le
    simp [Backed]
  have size := advice_len G w
  obtain ⟨t,q,inside,i,hit⟩ := cover (G w) (List.ne_nil_of_length_pos
    (by rw [size];exact List.length_pos_of_ne_nil ne))
  let a := line T (G w) t q i
  let y := (A.lift (Prod.fst : Input α → α)).retainInput (G w)
  have seen : Stored T (G w) t q i y := ⟨y.length-1,hit,by omega⟩
  have full : History.output T w.length a = y :=
    (spells T inside seen).2 _ ((frame_bounds ..).1.trans_lt (inside.trans_eq size))
  refine ⟨a,full,fun p pre => ?_⟩
  have sub : G p <+: G w := by
    rw [List.prefix_iff_eq_take,advice_len,← (causal w).2,← List.prefix_iff_eq_take.mp pre]
  have good : Backed T D L (G p) a := (pin w).backed cost sub inside hit
  refine ⟨good,?_⟩
  have bound := (output_take T pre.length_le a).2
  rw [full,show y.length = w.length by simp [y]] at bound
  refine ⟨bound,?_⟩
  unfold Backed at good
  dsimp only at good
  rw [advice_len] at good
  rcases good with silent|⟨s,z,j,early,_,_,_,copies⟩
  · simp [silent]
  by_cases empty : (History.output T p.length a).length = 0
  · omega
  obtain ⟨u,l,_,_,_,lt,lead,_⟩ := copies 0 (by simp;omega)
  rw [advice_len] at lt
  omega

end Pace

end CellularAutomata.UniformLocal
