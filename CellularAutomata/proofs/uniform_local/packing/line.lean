import CellularAutomata.defs

/-!
# Sharing streams on a line

A site either updates one stream by a finite transducer or copies a
stream to a different track. All other streams pass through. Site `j`
processes row `t` at tick `j+t+1`, independently of the branches it
forwards. A missing pulse is distinct from any input to the transducer.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

structure Pipe (α S X : Type) where
  seed : S
  send : α → S → X → S × X

namespace Pipe

variable {α S X I : Type} (P : Pipe α S X)

def run (a : α) (input : Trace X) : ℕ → S × X
  | 0 => P.send a P.seed (input 0)
  | t+1 => P.send a (run a input t).1 (input (t+1))

def feed (input : Trace X) (a : α) : Trace X := fun t => (P.run a input t).2

def scan (input : Trace X) (w : Word α) := w.foldl P.feed input

theorem append (input : Trace X) (u v : Word α) :
    P.scan input (u ++ v) = P.scan (P.scan input u) v := List.foldl_append

theorem snoc (input : Trace X) (w : Word α) (a : α) :
    P.scan input (w ++ [a]) = P.feed (P.scan input w) a := by
  rw [scan,List.foldl_append]; rfl

inductive Op (α I : Type)
  | copy (i j : I)
  | add (i : I) (a : α)
  deriving Inhabited, DecidableEq, Fintype

variable [DecidableEq I]

def Op.act (u : I → Word α) : Op α I → I → Word α
  | .copy i j => Function.update u j (u i)
  | .add i a => Function.update u i (u i ++ [a])

def tapes (ops : Word (Op α I)) := ops.foldl Op.act (fun _ => [])

theorem tapes_snoc (ops : Word (Op α I)) (a : Op α I) :
    tapes (ops ++ [a]) = Op.act (tapes ops) a := by rw [tapes,List.foldl_append]; rfl

def route (s : S) (x : I → X) : Op α I → S × (I → X)
  | .copy i j => (P.seed,Function.update x j (x i))
  | .add i a =>
    let y := P.send a s (x i)
    (y.1,Function.update x i y.2)

abbrev Site (S X I : Type) := S × Option (I → X)

def idle : Site S X I := (P.seed,none)

def step (a : Op α I) (incoming : Option (I → X)) (s : Site S X I) : Site S X I :=
  incoming.elim P.idle fun u =>
    let v := P.route s.1 u a
    (v.1,some v.2)

variable (input : Trace X) (code : ℕ → Op α I)

def line : ℕ → ℕ → Site S X I
  | 0,_ => P.idle
  | t+1,0 => P.step (code 0) (some (fun _ => input t)) (line t 0)
  | t+1,j+1 => P.step (code (j+1)) (line t j).2 (line t (j+1))

private theorem before {t j : ℕ} (le : t ≤ j) : P.line input code t j = P.idle := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    cases j with
    | zero => omega
    | succ j => rw [line,ih (by omega)]; rfl

private def store (u : I → Word α) (t : ℕ) : Op α I → S
  | .copy _ _ => P.seed
  | .add i a => (P.run a (P.scan input (u i)) t).1

private def values (u : I → Word α) (t : ℕ) := fun i => P.scan input (u i) t

private theorem routed (u : I → Word α) (a : Op α I) (t : ℕ) :
    P.step a (some (P.values input u t))
      (if t = 0 then P.idle else
        (P.store input u (t-1) a,some (P.values input (Op.act u a) (t-1)))) =
      (P.store input u t a,some (P.values input (Op.act u a) t)) := by
  cases a with
  | copy i j =>
    refine Prod.ext rfl (congrArg some ?_)
    funext k
    by_cases eq : k = j <;> simp [route,Op.act,values,eq]
  | add i a =>
    have eq (s : S) (v : Option (I → X))
        (same : P.send a s (P.scan input (u i) t) = P.run a (P.scan input (u i)) t) :
        P.step (.add i a) (some (P.values input u t)) (s,v) =
          (P.store input u t (.add i a),some (P.values input (Op.act u (.add i a)) t)) := by
      simp only [step,Option.elim_some,route,values,same,store,Prod.mk.injEq,true_and,
        Option.some.injEq]
      funext k
      by_cases e : k = i <;> simp [Op.act,values,e,snoc,feed]
    cases t with
    | zero => exact eq _ _ rfl
    | succ t => exact eq _ _ rfl

private def entry (t : ℕ) : ℕ → Option (I → X)
  | 0 => some fun _ => input t
  | j+1 => (P.line input code t j).2

private theorem read_site (j : ℕ) (u : I → Word α)
    (inbound : ∀ t, P.entry input code (j+t) j = some (P.values input u t)) (t : ℕ) :
    P.line input code (j+t+1) j =
      (P.store input u t (code j),some (P.values input (Op.act u (code j)) t)) := by
  have next (r : ℕ) : P.line input code (r+1) j =
      P.step (code j) (P.entry input code r j) (P.line input code r j) := by
    cases j <;> rfl
  induction t with
  | zero =>
    have init := inbound 0
    rw [Nat.add_zero] at init
    rw [next,init,before _ _ _ (by omega)]
    exact routed _ _ _ _ 0
  | succ t ih =>
    rw [next,inbound,← Nat.add_assoc j t,ih]
    exact routed _ _ _ _ (t+1)

omit [DecidableEq I] in
def Loaded (code : ℕ → Op α I) (ops : Word (Op α I)) :=
  ∀ j, ∀ h : j < ops.length, code j = ops[j]

private theorem entry_eq {ops : Word (Op α I)} (load : Loaded code ops) (t : ℕ) :
    P.entry input code (ops.length+t) ops.length = some (P.values input (tapes ops) t) := by
  induction ops using List.reverseRecOn generalizing t with
  | nil => rw [List.length_nil,Nat.zero_add]; rfl
  | append_singleton ops a ih =>
    have pre : Loaded code ops := by
      intro j lt
      rw [load j (by simp; omega),List.getElem_append_left lt]
    have last : code ops.length = a := by
      rw [load _ (by simp),List.getElem_append_right le_rfl]; simp
    rw [List.length_append,List.length_singleton,entry,
      show ops.length+1+t = ops.length+t+1 by omega,read_site _ _ _ _ _ (ih pre),last,tapes_snoc]

/-- The value on every track immediately after the last loaded site.
The rest of the layout can be arbitrary. -/
theorem output {ops : Word (Op α I)} (load : Loaded code ops) (a : Op α I)
    (here : code ops.length = a) (t : ℕ) :
    (P.line input code (ops.length+t+1) ops.length).2 =
      some (fun i => P.scan input (tapes (ops ++ [a]) i) t) := by
  rw [read_site _ _ _ _ _ (P.entry_eq input code load),here,tapes_snoc]
  rfl

/- Space out the rows at the source only. In a gap a site retains
its memory, but does not repeat the last pulse to the next site. -/
private def hold (a : Op α I) (x : Option (I → X)) (s : Site S X I) : Site S X I :=
  if x.isSome then P.step a x s else (s.1,none)

def spaced (c : ℕ) : ℕ → ℕ → Site S X I
  | 0,_ => P.idle
  | t+1,0 => P.hold (code 0) (if c ∣ t then some (fun _ => input (t/c)) else none)
      (spaced c t 0)
  | t+1,j+1 => P.hold (code (j+1)) (spaced c t j).2 (spaced c t (j+1))

private theorem waiting (c : ℕ) {t j : ℕ} (le : t ≤ j) :
    P.spaced input code c t j = P.idle := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    cases j with
    | zero => omega
    | succ j => rw [spaced,ih (by omega),ih (by omega)]; rfl

private theorem present (j t : ℕ) : (P.entry input code (j+t) j).isSome := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have next : P.line input code (j+t+1) j =
        P.step (code j) (P.entry input code (j+t) j) (P.line input code (j+t) j) := by
      cases j <;> rfl
    rw [entry,Nat.succ_add,next]
    cases h : P.entry input code (j+t) j with
    | none => rw [h] at ih; contradiction
    | some => rfl

private theorem stutter (c j a : ℕ) :
    let s := P.line input code (j+a/c+1) j
    P.spaced input code c (j+a+1) j = (s.1,if c ∣ a then s.2 else none) := by
  induction j using Nat.strong_induction_on generalizing a with
  | ind j ih =>
    have step (b : ℕ) :
        P.spaced input code c (j+b+1) j =
          P.hold (code j) (if c ∣ b then P.entry input code (j+b/c) j else none)
            (P.spaced input code c (j+b) j) := by
      cases j with
      | zero => simp only [Nat.zero_add,spaced,entry]
      | succ j => rw [spaced,Nat.succ_add,ih j (Nat.lt_succ_self _),entry,Nat.succ_add j (b/c)]
    have ordinary (b : ℕ) : P.line input code (j+b+1) j =
        P.step (code j) (P.entry input code (j+b) j) (P.line input code (j+b) j) := by
      cases j <;> rfl
    induction a with
    | zero =>
      dsimp only
      rw [step 0,Nat.zero_div,ite_eq_left (dvd_zero c),hold,
        ite_eq_left (P.present input code j 0),ordinary 0,Nat.add_zero,
        waiting _ _ _ _ le_rfl,before _ _ _ le_rfl]
      rfl
    | succ a prev =>
      dsimp only
      rw [step,← Nat.add_assoc j a 1,prev]
      by_cases tick : c ∣ a+1
      · simp only [ite_eq_left tick,Nat.succ_div_of_dvd tick,hold,present,ite_true]
        rw [ordinary (a/c+1)]
        rfl
      simp only [ite_eq_right tick,Nat.succ_div_of_not_dvd tick]
      rfl

theorem spaced_eq {c : ℕ} (pos : 0 < c) (j t : ℕ) :
    P.spaced input code c (j+c*t+1) j = P.line input code (j+t+1) j := by
  simpa only [Nat.mul_div_cancel_left _ pos,ite_eq_left (dvd_mul_right ..)] using
    P.stutter input code c j (c*t)

end Pipe
end CellularAutomata.UniformLocal.Pace.Packing
