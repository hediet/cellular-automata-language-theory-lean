import CellularAutomata.proofs.advice_theory.chunks.plate

/-!
# Running the panel on a clock tap and the station taps

The two guards physically isolate the motor from the next group.
The only information about time supplied to the guards is the two
bits at the clock tap. At a restart use the incoming files and the
previously stored data, including on the row of a snapshot.
-/

namespace CellularAutomata.Advice.Unary.Plate

open UniformLocal.Pace.Packing Station Cursor Refresh

variable {σ E X : Type} {G b B : ℕ} (timer : X → Bool × Bool) (file : X → Files σ E)
    (s : Bool) (i : σ) (m b : ℕ) (input : Feed G σ E)

private theorem save (pos : 0 < B) (t j : ℕ) :
    (if command B m t = some true then saveAt (bank (before B b input t) j) s i
      else snapAt s i B m b input t j) = snapAt s i B m b input (t+1) j := by
  simp only [snapAt,snap m pos t]
  split
  · subst t; simp
  · simp only [show date B m < t+1 ↔ date B m < t by omega]

def Fits (B : ℕ) (w : ℕ → Word X) :=
  (∀ t, (w t).length = span G b) ∧
  ∀ t, boundaryRow B t →
    ((marks G b).zip (w t)).map (fun z => ink z.1 (file z.2)) =
      tags G b (input (t/B-1))

private theorem active (pos : 0 < B) (enough : work G b < B) {w : ℕ → Word X}
    (fits : Fits file b input B w) (t j : ℕ) (hit : j < span G b)
    (l r : Option (Site σ E))
    (left : lookup l = if j = 0 then none else some (bank (before B b input t) (j-1)))
    (right : lookup r = neighbour (before B b input t) (span G b) (j+1)) :
    (machine timer file s i).step ((w t)[j]'(by rw [fits.1];exact hit))
      (command B m t) l (cell s i B m b input t j) r =
      (cell s i B m b input (t+1) j,command B m t) := by
  simp only [machine,cell,save s i m b input pos,left,right]
  by_cases on : boundaryRow B t
  · have atTap := congrArg (fun u => u[j]?) (fits.2 t on)
    have hj : j < (marks G b).length := by simpa
    have hz : j < ((marks G b).zip (w t)).length := by simp [fits.1,hit]
    have htag : j < (tags G b (input (t/B-1))).length := by simp [tags,span_eq,hit]
    simp only [List.getElem?_map,List.getElem?_eq_getElem hz,List.getElem?_eq_getElem htag,
      Option.map_some,Option.some.injEq,List.getElem_zip] at atTap
    have endBit : (neighbour (before B b input t) (span G b) (j+1)).isNone =
        decide (j+1 = span G b) := by
      by_cases eq : j+1 = span G b
      · simp [neighbour,eq]
      simp [neighbour,show j+1 < span G b by omega,eq]
    simp only [command,ite_eq_left on,Option.isSome_some,ite_true,
      List.getElem?_eq_getElem hj,Option.getD_some,atTap,endBit,
      restart_step b input pos enough t j hit on]
  simp only [command,ite_eq_right on,Option.isSome_none,Bool.false_eq_true,ite_false,
    coast_step b input t j hit on]

private def bus (B m t : ℕ) (p : Option Bool) (j : ℕ) :=
  if j = 0 then p else command B m t

private theorem step (pos : 0 < B) (enough : work G b < B)
    {w : ℕ → Word X} (fits : Fits file b input B w) (t : ℕ) (head padIn : X)
    (eq : timer head = (pulse B t,decide (t = m))) (p : Option Bool) :
    (machine timer file s i).Tick (head :: (w t ++ [padIn])) (lineAt s i B m b input t)
      (lineAt s i B m b input (t+1)) (bus B m t p) := by
  refine ⟨by simp [lineAt,fits.1],by simp [lineAt,fits.1],?_⟩
  intro j hj l r left right
  simp only [List.length_cons,List.length_append,List.length_nil,fits.1] at hj right
  cases j with
  | zero =>
    simp only [lineAt,List.getElem_cons_zero,bus,ite_true,Nat.succ_ne_zero,ite_false,machine,eq,
      clock m pos]
  | succ j =>
    let c := cell s i B m b input t
    let z := (List.range (span G b)).map c
    have len : z.length = span G b := by simp [z]
    by_cases hit : j < span G b
    · have first : lookup l = if j = 0 then none else some (bank (before B b input t) (j-1)) := by
        rw [left (by omega),Nat.add_sub_cancel]
        cases j with
        | zero => rfl
        | succ j =>
          have inside : j < z.length := by omega
          change lookup ((z ++ [pad])[j]?) = _
          rw [List.getElem?_append_left inside,List.getElem?_eq_getElem inside]
          simp [z,c,cell,lookup]
      have last : lookup r = neighbour (before B b input t) (span G b) (j+1) := by
        rw [right (by omega)]
        change lookup ((z ++ [pad])[j+1]?) = _
        by_cases lt : j+1 < z.length
        · rw [List.getElem?_append_left lt,List.getElem?_eq_getElem lt]
          simp [z,c,cell,lookup,neighbour,show j+1 < span G b by omega]
        rw [List.getElem?_append_right (by omega)]
        simp [neighbour,show j+1 = span G b by omega,len,pad,lookup]
      have go := active timer file s i m b input pos enough fits t j hit l r first last
      simp only [lineAt,List.getElem_cons_succ,List.getElem_append_left
          (show j < (w t).length by rw [fits.1];exact hit),
        List.getElem_append_left
          (show j < ((List.range (span G b)).map (cell s i B m b input t)).length by simpa),
        List.getElem_append_left
          (show j < ((List.range (span G b)).map (cell s i B m b input (t+1))).length by simpa),
        List.getElem_map,List.getElem_range,bus,Nat.succ_ne_zero,ite_false]
      exact go
    have endAt : j = span G b := by omega
    subst j
    simp [lineAt,machine,bus,pad,fits.1]

theorem runs (pos : 0 < B) (enough : work G b < B)
    {w : ℕ → Word X} (fits : Fits file b input B w) {head : ℕ → X}
    (eq : ∀ t, timer (head t) = (pulse B t,decide (t = m))) (padIn : X)
    {T : ℕ} (past : date B m < T) :
    (machine timer file s i).Runs (fun t => head t :: (w t ++ [padIn])) (layout σ E G b) T
      (result s i G b (page b input (m/B+1))) := by
  intro y
  refine ⟨lineAt s i B m b input,fun t => bus B m t (y t),started ..,fun _ => rfl,
    fun t => step timer file s i m b input pos enough fits t _ _ (eq t) _,
    printed s i m b input pos enough past,?_⟩
  exact fun t le => (stable s i B m b input (past.trans_le le)).trans
    (stable s i B m b input past).symm

theorem idle (x : X) (n T : ℕ) :
    (machine timer file s i).Runs (fun _ => List.replicate n x) (List.replicate n pad) T [] := by
  induction n with
  | zero => exact .blank _ _
  | succ n ih =>
    have one : (machine timer file s i).Runs (fun _ => [x]) [pad] T [] := by
      intro y
      refine ⟨fun _ => [pad],fun t _ => y t,rfl,fun _ => rfl,fun _ =>
        ⟨rfl,rfl,?_⟩,rfl,fun _ _ => rfl⟩
      intro j h _ _ _ _
      simp at h
      subst j
      rfl
    simpa only [List.replicate_succ,List.singleton_append,List.nil_append] using one.append ih

end CellularAutomata.Advice.Unary.Plate
