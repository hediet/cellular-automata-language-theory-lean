import CellularAutomata.proofs.uniform_local.pace.registers

/-!
# Reading a nondeterministic output tape

An edge goes from `parent` to `i`, appending `emit`. At each state we
can either extend *all* entries of the preceding bank along all enabled
edges, or carry our own entries along one designated incoming edge.
The choice must be observable at the current input prefix.
-/

namespace CellularAutomata.UniformLocal.Readers

structure Net (X I E β : Type) where
  first : I → Bool
  on : X → I → E → Bool
  parent : X → I → E → I
  emit : X → I → E → Word β

namespace Net

variable {X I E β : Type} (N : Net X I E β)

section Values

variable [Alphabet β] [Alphabet E]

def step (row : I → Finset (Word β)) (a : X) (i : I) : Finset (Word β) :=
  (Finset.univ.filter (N.on a i · = true)).biUnion fun e =>
    (row (N.parent a i e)).image (· ++ N.emit a i e)

theorem step_mem {row : I → Finset (Word β)} {a : X} {i : I} {v : Word β} :
    v ∈ N.step row a i ↔
      ∃ e, N.on a i e = true ∧ ∃ u ∈ row (N.parent a i e), u ++ N.emit a i e = v := by
  simp [step]

def values (w : Word X) : I → Finset (Word β) :=
  w.foldl N.step (fun i => if N.first i then {[]} else ∅)

theorem start (i : I) : N.values [] i = if N.first i then {[]} else ∅ := rfl

theorem next (p : Word X) (a : X) (i : I) :
    N.values (p ++ [a]) i = N.step (N.values p) a i := by simp [values]

end Values

set_option synthInstance.maxSize 1024

variable (B : Bank X I β) (route : Word X → X → I → Option E)

private abbrev Key (E : Type) (B : Bank X I β) := E × B.Key
private abbrev Register (E : Type) (B : Bank X I β) := B.P.R ⊕ I × Key E B

private def command (a : X) (choice : I → Option E) (old : B.P.R → B.P.R × Word β) :
    Register E B → Register E B × Word β
  | .inl r => (.inl (old r).1,(old r).2)
  | .inr (i,k) =>
    match choice i with
    | some e => (.inr (N.parent a i e,k),N.emit a i e)
    | none => (.inl (B.reg (N.parent a i k.1) k.2),N.emit a i k.1)

private def activate (a : X) (choice : I → Option E) (old : I → B.Key → Bool)
    (prev : I → Key E B → Bool) (i : I) (k : Key E B) : Bool :=
  match choice i with
  | some e => prev (N.parent a i e) k
  | none => N.on a i k.1 && old (N.parent a i k.1) k.2

private def live : Word X → I → Key E B → Bool :=
  List.reverseRec (motive := fun _ => I → Key E B → Bool)
    (fun i _ => N.first i)
    (fun p a prev => N.activate B a (route p a) (B.live p) prev)

private theorem active (p : Word X) (a : X) :
    N.live B route (p ++ [a]) =
      N.activate B a (route p a) (B.live p) (N.live B route p) := by
  simp only [live,List.reverseRec_concat]

variable [Alphabet X] [Alphabet I] [Alphabet E] (hr : View route)

def branch : Bank X I β where
  P := {
    R := Register E B
    cmd := fun p a => N.command B a (route p a) (B.P.cmd p a)
    seen := (View.letter.pair hr Prod.mk).pair B.P.seen (fun x => N.command B x.1 x.2)
  }
  Key := Key E B
  reg i k := .inr (i,k)
  live := N.live B route
  seen := by
    have obs := (View.letter.pair hr Prod.mk).pair (View.delay B.live B.seen) Prod.mk
    let f := fun q (d : (X × (I → Option E)) × (I → B.Key → Bool)) =>
      N.activate B d.1.1 d.1.2 d.2 q
    have prev := obs.previous (N.live B route) f (N.active B route)
    simp only [active]
    exact prev.pair obs f

private theorem copy (w : Word X) (r : B.P.R) :
    (N.branch B route hr).P.val w (.inl r) = B.P.val w r := by
  induction w using List.reverseRecOn generalizing r with
  | nil => simp
  | append_singleton p a ih =>
    rw [Player.snoc,Player.snoc]
    exact congrArg (· ++ (B.P.cmd p a r).2) (ih _)

variable [Alphabet β]

theorem branch_start (i : I) : (N.branch B route hr).out [] i = N.values [] i := by
  ext v
  rw [Bank.mem,start]
  simp only [Player.empty,branch,live,List.reverseRec_nil]
  cases N.first i <;> simp

theorem extend (p : Word X) (a : X) (i : I) (merge : route p a i = none) :
    (N.branch B route hr).out (p ++ [a]) i = N.step (B.out p) a i := by
  let D := N.branch B route hr
  have liveAt (e : E) (k : B.Key) :
      D.live (p ++ [a]) i (e,k) = (N.on a i e && B.live p (N.parent a i e) k) := by
    change N.live B route (p ++ [a]) i (e,k) = _
    simp only [active,activate,merge]
  have readAt (e : E) (k : B.Key) :
      D.P.val (p ++ [a]) (D.reg i (e,k)) =
        B.P.val p (B.reg (N.parent a i e) k) ++ N.emit a i e := by
    have cmd : D.P.cmd p a (D.reg i (e,k)) =
        (.inl (B.reg (N.parent a i e) k),N.emit a i e) := by
      simp only [D,branch,command,merge]
    rw [Player.snoc,cmd]
    exact congrArg (· ++ N.emit a i e) (N.copy B route hr p _)
  ext v
  rw [Bank.mem,step_mem]
  constructor
  · rintro ⟨⟨e,k⟩,ok,eq⟩
    rw [liveAt,Bool.and_eq_true] at ok
    rw [readAt] at eq
    exact ⟨e,ok.1,_,B.mem.mpr ⟨k,ok.2,rfl⟩,eq⟩
  · rintro ⟨e,ok,u,hu,rfl⟩
    obtain ⟨k,hk,rfl⟩ := B.mem.mp hu
    exact ⟨(e,k),by rw [liveAt,ok,hk];rfl,readAt e k⟩

theorem carry (p : Word X) (a : X) (i : I) (e : E) (chosen : route p a i = some e) :
    (N.branch B route hr).out (p ++ [a]) i =
      ((N.branch B route hr).out p (N.parent a i e)).image (· ++ N.emit a i e) := by
  let D := N.branch B route hr
  have liveAt (k : D.Key) :
      D.live (p ++ [a]) i k = D.live p (N.parent a i e) k := by
    change N.live B route (p ++ [a]) i k = _
    rw [active,activate,chosen];rfl
  have readAt (k : D.Key) :
      D.P.val (p ++ [a]) (D.reg i k) =
        D.P.val p (D.reg (N.parent a i e) k) ++ N.emit a i e := by
    have cmd : D.P.cmd p a (D.reg i k) = (D.reg (N.parent a i e) k,N.emit a i e) := by
      simp only [D,branch,command,chosen]
    rw [Player.snoc,cmd]
  change D.out _ _ = (D.out _ _).image _
  simp only [Bank.out,liveAt,readAt,Finset.image_image,Function.comp_def]

end Net

end CellularAutomata.UniformLocal.Readers
