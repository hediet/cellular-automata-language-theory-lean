import CellularAutomata.proofs.advice_theory.fractional.echo
import CellularAutomata.proofs.advice_theory.fractional.classes

namespace CellularAutomata.Fractional.Echo

open FiniteStateTransducer

/-- Two interleaved suffix scans count marks up to two. Only the even
subsequence drives the clock; odd letters are unrestricted payload. -/
private abbrev Flags := Bool × Bool

private def step (s : Flags) (x : Bool) : Flags :=
  (x || s.1, (x && s.1) || s.2)

private def report (s : Flags) (x : Bool) : Tag :=
  (s.1 && !s.2, x && !s.1, x && s.1 && !s.2, x)

def scan : FiniteStateTransducer Bool Tag where
  Q := Flags × Flags × Tag
  q0 := default
  δ s x := (step s.2.1 x,s.1,report s.2.1 x)
  f := fun s => s.2.2

def bit (w : Word Bool) (p : ℕ) := w[2*p]? = some true
def seen (w : Word Bool) (p : ℕ) := ∃ b, p ≤ b ∧ bit w b
def many (w : Word Bool) (p : ℕ) := ∃ a, p ≤ a ∧ bit w a ∧ seen w (a+1)

open Classical in
private noncomputable def flags (w : Word Bool) (p : ℕ) : Flags :=
  (decide (seen w p), decide (many w p))

private theorem absent {w : Word Bool} {p : ℕ} (h : w.length ≤ 2*p) :
    ¬ seen w p ∧ ¬ many w p := by
  have hb (a : ℕ) (ha : p ≤ a) : ¬ bit w a := by
    simp [bit,List.getElem?_eq_none (by omega : w.length ≤ 2*a)]
  exact ⟨fun ⟨a,ha,h'⟩ => hb a ha h',fun ⟨a,ha,h',_⟩ => hb a ha h'⟩

private theorem flags_step (w : Word Bool) (p : ℕ) (h : 2*p < w.length) :
    flags w p = step (flags w (p+1)) w[2*p] := by
  have one : seen w p ↔ bit w p ∨ seen w (p+1) := by
    constructor
    · rintro ⟨a,ha,h'⟩
      rcases ha.eq_or_lt with rfl|hl
      · exact .inl h'
      exact .inr ⟨a,hl,h'⟩
    · rintro (hp|⟨a,ha,h'⟩)
      · exact ⟨p,le_rfl,hp⟩
      exact ⟨a,by omega,h'⟩
  have two : many w p ↔ bit w p ∧ seen w (p+1) ∨ many w (p+1) := by
    constructor
    · rintro ⟨a,ha,h'⟩
      rcases ha.eq_or_lt with rfl|hl
      · exact .inl h'
      exact .inr ⟨a,hl,h'⟩
    · rintro (hp|⟨a,ha,h'⟩)
      · exact ⟨p,le_rfl,hp⟩
      exact ⟨a,by omega,h'⟩
  apply Prod.ext <;> apply Bool.eq_iff_iff.mpr <;> simp [flags,step,one,two,bit,h]

private theorem skip (w : Word Bool) (i : ℕ) :
    (scan.scanr_reduce (w.drop i)).2.1 = (scan.scanr_reduce (w.drop (i+1))).1 := by
  by_cases h : i < w.length
  · rw [List.drop_eq_getElem_cons h,scanr_reduce_cons]; rfl
  rw [List.drop_eq_nil_of_le (by omega : w.length ≤ i),
    List.drop_eq_nil_of_le (by omega : w.length ≤ i+1)]
  rfl

private theorem count (w : Word Bool) (p : ℕ) :
    (scan.scanr_reduce (w.drop (2*p))).1 = flags w p := by
  by_cases h : 2*p < w.length
  · rw [List.drop_eq_getElem_cons h,scanr_reduce_cons,flags_step w p h]
    change step (scan.scanr_reduce (w.drop (2*p+1))).2.1 _ = _
    rw [skip,show 2*p+1+1 = 2*(p+1) by omega,count w (p+1)]
  have ha := absent (by omega : w.length ≤ 2*p)
  rw [List.drop_eq_nil_of_le (by omega : w.length ≤ 2*p)]
  simp [flags,ha.1,ha.2]
  rfl
termination_by w.length - 2*p

theorem tag_eq (w : Word Bool) (p : ℕ) :
    ((tag (scan.advice w) p).1 = true ↔ seen w (p+1) ∧ ¬many w (p+1)) ∧
    (launch (tag (scan.advice w) p) = true ↔ bit w p ∧ ¬seen w (p+1)) ∧
    (returnBit (tag (scan.advice w) p) = true ↔ bit w p ∧ seen w (p+1) ∧ ¬many w (p+1)) := by
  by_cases h : 2*p < w.length
  · have eq : tag (scan.advice w) p = report (flags w (p+1)) w[2*p] := by
      unfold tag
      rw [List.getElem?_eq_getElem (by simpa using h : 2*p < (scan.advice w).length)]
      have key := scanr_get'_eq1 (M := scan) w ⟨2*p,h⟩
      simp only [Fin.getElem_fin] at key
      change (scan.scanr w)[2*p]'(by simpa using h) = _
      rw [key]
      change report (scan.scanr_reduce (w.drop (2*p+1))).2.1 _ = _
      rw [skip,show 2*p+1+1 = 2*(p+1) by omega,count]
    rw [eq]
    simp [launch,returnBit,report,flags,bit,h,and_assoc]
  have ha := absent (by omega : w.length ≤ 2*(p+1))
  simp [tag,launch,returnBit,bit,ha.1,List.getElem?_eq_none (by omega : w.length ≤ 2*p),
    List.getElem?_eq_none (by simp;omega : (scan.advice w).length ≤ 2*p)]

theorem payload (w : Word Bool) (i : ℕ) (h : i < w.length) :
    (scan.advice w)[i]'(by simpa using h) |>.2.2.2 = w[i] := by
  have key := scanr_get'_eq1 (M := scan) w ⟨i,h⟩
  simp only [Fin.getElem_fin] at key
  change (scan.scanr w)[i]'(by simpa using h) |>.2.2.2 = _
  rw [key]
  rfl

end CellularAutomata.Fractional.Echo
