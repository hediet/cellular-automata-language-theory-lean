import CellularAutomata.proofs.uniform_local.packing.line

/-!
# A finite processor per column of a two-sided cone

Column `j` holds both positions with `t + |p| = j`. Its update reads
the preceding row from itself and the two earlier columns. The origin
uses both signs from the same column. A row command and the current
column letter can also control the update, for epoch resets.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

structure Column (α E Q : Type) where
  init : α → Bool → Q × Q
  tick : α → E → Bool → Bool → Q → Q → Q → Q

namespace Column

variable {α β Q E I : Type} (C : Column α E Q) (z : Trace E) (f : Trace (Config Q))

structure Matches (a : α) (j : ℕ) : Prop where
  first : C.init a (decide (j = 0)) = (f 0 j,f 0 (-↑j))
  advance : ∀ t (p : ℤ), t+1+p.natAbs = j →
    C.tick a (z (t+1)) (decide (p = 0)) (decide (0 ≤ p))
      (f t (p-1)) (f t p) (f t (p+1)) = f (t+1) p

abbrev Row (Q : Type) := Option (Bool × Q × Q)
abbrev Bus (E Q : Type) := E × Row Q × Row Q × Option Q
abbrev Memory (Q : Type) := Option (Row Q × Row Q × Row Q) × Option Q

def slice (n t : ℕ) : Row Q :=
  let p : ℤ := (n : ℤ)-1-t
  if t < n then some (decide (p = 0),f t p,f t (-p)) else none

def latch (n t : ℕ) :=
  if 0 < n ∧ n ≤ t+1 then some (f (n-1) 0) else none

def bus (n t : ℕ) : Bus E Q :=
  (z t,slice f n t,slice f (n-1) t,latch f n t)

def empty (t : ℕ) : Bus E Q := (z t,none,none,none)

private def next (a : α) (e : E) : Row Q × Row Q × Row Q → Row Q
  | (some (_,r,l),some (true,c,_),_) =>
    let x := C.tick a e true true l c r
    some (true,x,x)
  | (some (_,r,l),some (false,b,c),some (_,u,v)) =>
    some (false,C.tick a e false true u b r,C.tick a e false false l c v)
  | _ => none

private def keep (x : Row Q) (old : Option Q) : Option Q :=
  match x with
  | none => old
  | some (last,q,_) => if last then some q else none

def pipe : Pipe α (Memory Q) (Bus E Q) where
  seed := (none,none)
  send a s x :=
    let y := s.1.elim (some (x.2.1.isNone,C.init a x.2.1.isNone)) (C.next a x.1)
    let done := keep y s.2
    ((some (y,x.2.1,x.2.2.1),done),(x.1,y,x.2.1,done))

variable {C z f} {a : α} {j : ℕ}

private theorem first_row (h : C.Matches z f a j) :
    some ((slice f j 0).isNone,C.init a (slice f j 0).isNone) = slice f (j+1) 0 := by
  have flag : (slice f j 0).isNone = decide (j = 0) := by cases j <;> simp [slice]
  rw [flag,h.first]
  simp [slice]

private theorem update (h : C.Matches z f a j) (t : ℕ) :
    C.next a (z (t+1)) (slice f (j+1) t,slice f j t,slice f (j-1) t) =
      slice f (j+1) (t+1) := by
  by_cases past : j ≤ t
  · have blank : slice f j t = none := by simp [slice,past]
    have out : slice f (j+1) (t+1) = none := by simp [slice,past]
    rw [blank,out]
    cases slice f (j+1) t <;> rfl
  let p : ℤ := j-(t:ℤ)-1
  have here : 0 ≤ p := by unfold p; omega
  have forward := h.advance t p (by unfold p; omega)
  have backward := h.advance t (-p) (by unfold p; omega)
  have c : slice f (j+1) t = some (false,f t (p+1),f t (-(p+1))) := by
    simp only [slice,ite_eq_left (by omega : t < j+1),
      show (↑(j+1 : ℕ) : ℤ)-1-t = p+1 by unfold p; omega,decide_eq_false (by omega : p+1 ≠ 0)]
  have m : slice f j t = some (decide (p=0),f t p,f t (-p)) := by
    simp only [slice,ite_eq_left (by omega : t < j),
      show (j : ℤ)-1-t = p by unfold p; omega]
  have target : slice f (j+1) (t+1) = some (decide (p=0),f (t+1) p,f (t+1) (-p)) := by
    simp only [slice,ite_eq_left (by omega : t+1 < j+1),
      show (↑(j+1 : ℕ) : ℤ)-1-↑(t+1 : ℕ) = p by unfold p; omega]
  rw [c,m,target]
  by_cases zero : p = 0
  · simp [zero] at forward ⊢
    simp [next,forward]
  have l : slice f (j-1) t = some (decide (p-1=0),f t (p-1),f t (-(p-1))) := by
    simp only [slice,ite_eq_left (by unfold p at *; omega : t < j-1),
      show (↑(j-1 : ℕ) : ℤ)-1-t = p-1 by unfold p; omega]
  simp only [l,decide_eq_false zero,next,← forward,← backward,decide_eq_true here,
    decide_eq_false (by omega : -p ≠ 0),decide_eq_false (by omega : ¬0 ≤ -p),
    show -(p+1) = -p-1 by omega,show -(p-1) = -p+1 by omega]

private theorem keep_eq (f : Trace (Config Q)) (j t : ℕ) :
    keep (slice f (j+1) (t+1)) (latch f (j+1) t) = latch f (j+1) (t+1) := by
  rcases lt_trichotomy (t+1) j with lt|eq|gt
  · simp [slice,keep,latch,lt,show (j:ℤ)-(t+1) ≠ 0 by omega,show j > t by omega]
  · subst j; simp [slice,keep,latch]
  simp [slice,keep,latch,show ¬ t < j by omega,show j ≤ t by omega,gt.le]

theorem run (h : C.Matches z f a j) (t : ℕ) :
    C.pipe.run a (bus z f j) t =
      ((some (slice f (j+1) t,slice f j t,slice f (j-1) t),latch f (j+1) t),
        bus z f (j+1) t) := by
  induction t with
  | zero =>
    have saved : keep (slice f (j+1) 0) none = latch f (j+1) 0 := by
      cases j <;> simp [slice,latch,keep]
      omega
    rw [Pipe.run]
    simp only [pipe,bus,Option.elim_none,first_row h,saved,Nat.add_sub_cancel]
  | succ t ih =>
    rw [Pipe.run,ih]
    simp only [pipe,bus,Option.elim_some,update h,keep_eq,Nat.add_sub_cancel]

def Realizes (C : Column α E Q) (z : Trace E) (f : Trace (Config Q)) (w : Word α) :=
  ∀ j, ∀ h : j < w.length, C.Matches z f w[j] j

theorem scan {w : Word α} (h : C.Realizes z f w) :
    C.pipe.scan (empty z) w = bus z f w.length := by
  induction w using List.reverseRecOn with
  | nil =>
    funext t
    simp [Pipe.scan,empty,bus,slice,latch]
  | append_singleton w a ih =>
    have pre : C.Realizes z f w := by
      intro j lt
      have found := h j (by simp; omega)
      rw [List.getElem_append_left lt] at found
      exact found
    have last := h w.length (by simp)
    rw [List.getElem_append_right le_rfl] at last
    simp only [Nat.sub_self,List.getElem_cons_zero] at last
    rw [Pipe.snoc,ih pre,List.length_append,List.length_singleton]
    funext t
    exact congrArg Prod.snd (run last t)

variable (A : CArtTransducer α β)

def ordinary : Column α Unit A.Q where
  init a start := (A.embed (some a),A.embed (if start then some a else none))
  tick _ _ _ _ := A.δ

theorem exact (w : Word α) :
    (ordinary A).Realizes (fun _ => ()) (A.nextt w) w := by
  intro j lt
  constructor
  · have left : word_to_config w (-↑j) = if j = 0 then some w[j] else none := by
      by_cases zero : j = 0
      · subst j; simp [word_to_config,lt]
      simp [word_to_config,zero]
    simp [ordinary,CellAutomaton.embed_config_apply,left,
      show word_to_config w (↑j) = some w[j] by simp [word_to_config,lt]]
  intro t p _
  rw [CellAutomaton.nextt_succ]
  rfl

/-- Every named nonempty endpoint is latched by its own deadline,
plus one step per preceding site. -/
theorem endpoint [DecidableEq I] (code : ℕ → Pipe.Op α I)
    {ops : Word (Pipe.Op α I)} (load : Pipe.Loaded code ops) (a : Pipe.Op α I)
    (here : code ops.length = a) (i : I) {w : Word α}
    (address : Pipe.tapes (ops ++ [a]) i = w) (pos : 0 < w.length)
    {t : ℕ} (enough : w.length ≤ t+1) :
    let result := ((ordinary A).pipe.line (empty (Q := A.Q) (fun _ => ())) code
      (ops.length+t+1) ops.length).2
    (result.bind fun x => (x i).2.2.2).map A.project = some (A.trace w (w.length-1)) := by
  dsimp only
  rw [Pipe.output _ _ _ load a here,Option.bind_some]
  simp only [address,scan (exact A w),bus,latch,ite_eq_left (And.intro pos enough),Option.map_some]
  rfl

end Column
end CellularAutomata.UniformLocal.Pace.Packing
