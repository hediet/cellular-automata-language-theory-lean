import CellularAutomata.proofs.uniform_local.pace.paths

/-!
# A bounded number of conflicts suffices

Guess the starting name, how many later offers to pass over, and one
answer per genuine conflict. These are finite guesses even if the first
relevant frame is arbitrarily far from the deadline. Empty frames and
repetitions of the same command cost nothing. The RT graph and the length
test for unchecked chunks discard bad guesses.
-/

namespace CellularAutomata.UniformLocal.Diagonal

open Chunks.Log (play)
open PrefixStableProof (first_true_or_default first_true_or_default_spec)

variable {α β X : Type} [Alphabet α] [Alphabet β] [Alphabet X] {k : ℕ}

set_option synthInstance.maxSize 1024

namespace Script

abbrev State (K k : ℕ) (β X : Type) :=
  Option (X × Fin (K+1) × Fin 2 × Block K (Command k β X))

variable (K : ℕ)

private def count (n : ℕ) : Fin (K+1) := ⟨min n K,by omega⟩

private def ready (x : X) (n : ℕ) (d : Fin 2) (s : List (Command k β X)) :
    State K k β X := some (x,count K n,d,pack K s)

private def pick (options : Finset (Command k β X)) (s : Block K (Command k β X)) :=
  if 1 < options.card then ((unpack s).headD default,pack K (unpack s).tail)
  else (first_true_or_default (fun a => decide (a ∈ options)),s)

def step : State K k β X → Page k β X → State K k β X × Word β
  | none,_ => (none,[])
  | some (x,n,d,s),e =>
    if d ≠ 0 then (some (x,n,0,s),[])
    else if (offer e x).Nonempty then
      if n.val ≠ 0 then (some (x,count K (n.val-1),0,s),[])
      else
        let a := pick K (offer e x) s
        (a.1.1.map (fun j => (j.2,count K 0,j.1,a.2)),unpack a.1.2)
    else (some (x,n,0,s),[])

private theorem choose {e : Page k β X} {x : X} {a : Command k β X}
    (here : a ∈ offer e x) (s : List (Command k β X)) (room : s.length + conflict e x ≤ K) :
    ∃ r : List (Command k β X), r.length = s.length + conflict e x ∧
      step K (ready K x 0 0 r) e =
        (a.1.map fun j => (j.2,count K 0,j.1,pack K s),unpack a.2) := by
  suffices ∃ r : List (Command k β X), r.length = s.length + conflict e x ∧
      pick K (offer e x) (pack K r) = (a,pack K s) by
    obtain ⟨r,len,h⟩ := this
    exact ⟨r,len,by simp [ready,step,show (offer e x).Nonempty from ⟨a,here⟩,h,count]⟩
  by_cases many : 1 < (offer e x).card
  · rw [conflict,ite_eq_left many] at room
    exact ⟨a::s,by simp [conflict,many],by simp [pick,many,
      List.take_of_length_le (show (a::s).length ≤ K by simpa)]⟩
  · have eq : (fun c => decide (c ∈ offer e x)) = fun c => decide (a = c) := by
      funext c
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨Finset.card_le_one.mp (by omega) a here c,fun h => h ▸ here⟩
    exact ⟨s,by simp [conflict,many],by rw [pick,ite_eq_right many,eq,first_true_or_default_spec]⟩

variable (f : ℕ → Page k β X)

private theorem stop (m : ℕ) : play (step K) f m none = [] := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [play,step,ih,List.append_nil]

private theorem delay (m : ℕ) (x : X) (s : List (Command k β X)) (d : Fin 2) :
    play (step K) f (m+d.val) (ready K x 0 d s) = play (step K) f m (ready K x 0 0 s) := by
  fin_cases d
  · rfl
  · change play (step K) f (m+1) (ready K x 0 1 s) = _
    rw [play]
    exact List.append_nil _

private theorem follow {m : ℕ} {x : X} {v : Word β} {b : ℕ} (path : Path f m x v b)
    (bound : b ≤ K) :
    ∃ s : List (Command k β X), s.length = b ∧ play (step K) f m (ready K x 0 0 s) = v := by
  induction path with
  | stop here =>
    obtain ⟨r,len,h⟩ := choose K here [] (by simpa)
    exact ⟨r,by simpa using len,by rw [play,h];simp only [Option.map_none,stop,List.nil_append]⟩
  | @link m x z d y u b here prev ih =>
    obtain ⟨s,len,eq⟩ := ih (by omega)
    obtain ⟨r,hr,picked⟩ := choose K here s (by omega)
    refine ⟨r,by omega,?_⟩
    rw [play,picked]
    change play (step K) f (m+1+d.val) (ready K y 0 d s) ++ unpack z = _
    rw [delay,eq]

private theorem later_zero (x : X) (m n : ℕ) (le : n ≤ m) : later f x m n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [later,ih (by omega),show ¬m ≤ n by omega]

private theorem wait (x : X) (s : List (Command k β X)) {m n : ℕ} (le : m ≤ n)
    (room : later f x m n ≤ K) :
    play (step K) f n (ready K x (later f x m n) 0 s) =
      play (step K) f m (ready K x 0 0 s) := by
  induction n, le using Nat.le_induction with
  | base => rw [later_zero f x m m le_rfl]
  | succ n ge ih =>
    have link : step K (ready K x (later f x m (n+1)) 0 s) (f n) =
        (ready K x (later f x m n) 0 s,[]) := by
      simp only [step,ready,ne_eq,not_true_eq_false,ite_false,count,min_eq_left room]
      by_cases hit : (offer (f n) x).Nonempty
      · simp [hit,later,ge]
      · simp [hit,later,ge]
        rw [later] at room;omega
    rw [play,link,List.append_nil]
    exact ih (by rw [later] at room;omega)

theorem recover {n : ℕ} {v : Word β} (read : Reads f n v K) :
    ∃ s, play (step K) f n s = v := by
  obtain ⟨m,le,x,b,h,size,late⟩ := read
  obtain ⟨s,_,eq⟩ := follow K f h size
  exact ⟨_,(wait K f x s le late).trans eq⟩

end Script

theorem chunked_of_reads {A : Advice α β} (graph : A.graph_language ∈ ℒ (CA_rt (α × β)))
    {B : Advice α (Page k β X)} (two : Nonempty B.IsTwoStageAdvice)
    (f : Word α → ℕ → Page k β X) (eq : ∀ w, B w = (List.range w.length).map (f w))
    (K : ℕ) (read : ∀ w, w ≠ [] → Reads (f w) w.length (A w) K) : A.IsChunked := by
  let _ : Alphabet (Block K (Command k β X)) := by infer_instance
  apply Fractional.restartable_iff_chunked.mp
  apply Chunks.of_guesses graph (fun s w => play (Script.step K) (f w) w.length s)
  · intro s
    simpa only [List.map_id,ite_self,List.append_nil] using
      Chunks.Log.guess (Script.step K) id [] two f eq s
  · exact fun w ne => Script.recover K _ (read w ne)

theorem Bounded.chunked {A : Advice α β} {T : Table (Option α) (Option β)}
    {C : CArtTransducer α (T.Slot → X)} (h : Bounded T C A)
    (graph : A.graph_language ∈ ℒ (CA_rt (α × β))) : A.IsChunked := by
  obtain ⟨B,two,eq⟩ := log_two T C
  obtain ⟨K,read⟩ := h.2
  exact chunked_of_reads graph two _ eq K read

end CellularAutomata.UniformLocal.Diagonal
