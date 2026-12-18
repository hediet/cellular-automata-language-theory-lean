import CellularAutomata.proofs.uniform_local.pace.archive
import CellularAutomata.proofs.uniform_local.pace.guards

/-!
# Exact readings after the requested input has arrived

An archive might read an entire word long before its last letter.
On a single causal bit lift we can rule out all but a bounded lead,
simultaneously on the whole prefix tree. Delay the readings by up to
that bound. The resulting bank reads each affordable length `r` on a
prefix of length *at least* `r`. In particular full words are read at
their exact deadlines. The causal lift is not assumed to be CART.
-/

namespace CellularAutomata.UniformLocal.Pace

open Visibility

variable {α β I : Type} [Alphabet α] [Alphabet β] [Alphabet I]
    {A : Advice α β} {c q : ℕ} {F : I → Machine α β}

def Punctual (A : Advice α β) (c : ℕ) (F : I → Machine α β) (v : Word (Input α)) :=
  ∀ p, p <+: v → ∀ s r, 0 < r → r+c*s.length ≤ p.length →
    ∃ x, r ≤ x ∧ x ≤ p.length ∧ ∃ i,
      endpoint (F i) (p.take x) = root (((A.lift Prod.fst).retainInput (p ++ s)).take r)

namespace Punctual

omit [Alphabet β] [Alphabet I] in
theorem full {v p : Word (Input α)} (ok : Punctual A c F v)
    (sub : p <+: v) (ne : p ≠ []) :
    ∃ i, endpoint (F i) p = root ((A.lift Prod.fst).retainInput p) := by
  obtain ⟨x,lo,hi,i,eq⟩ := ok p sub [] p.length (List.length_pos_of_ne_nil ne) (by simp)
  rw [le_antisymm hi lo,List.take_length,List.append_nil,
    List.take_of_length_le (advice_len ..).le] at eq
  exact ⟨i,eq⟩

omit [Alphabet α] [Alphabet β] [Alphabet I] in
private def forecast (F : I → Machine α β) (p : Word (Input α)) (i : I) :=
  ((endpoint (F i) p).payload.map Prod.fst).map Prod.snd

omit [Alphabet β] [Alphabet I] in
private theorem timely {v p : Word (Input α)} (safe : Guards.Safe (forecast F) v (fun _ => q))
    (sub : p <+: v) (s : Word (Input α)) {x r : ℕ} {i : I}
    (le : x ≤ p.length) (paid : r ≤ p.length)
    (hit : endpoint (F i) (p.take x) =
      root (((A.lift Prod.fst).retainInput (p ++ s)).take r)) :
    r ≤ x+q := by
  have same (j : ℕ) (bound : j ≤ p.length) : v.take j = p.take j := by
    obtain ⟨t,rfl⟩ := sub
    exact List.take_append_of_le_length bound
  apply safe r (paid.trans sub.length_le) x i
  let u := ((A.lift (Prod.fst : Input α → α)).retainInput (p ++ s)).take r
  have len : u.length = r := List.length_take_of_le (by simp;omega)
  have raw : u.map Prod.fst = p.take r := by
    unfold u
    rw [List.map_take,Advice.retainInput_fst,List.take_append_of_le_length paid]
  change endpoint _ _ = root u at hit
  rw [forecast,same _ le,hit,root,tip_payload _ _ (by omega),same _ paid,raw]

omit [Alphabet β] [Alphabet I] in
private theorem shift (q : ℕ) :
    ∃ U : Fin (q+1) → Table (Option (Input α)) (Option (Input α)),
      ∀ p x, 0 < x → x ≤ p.length → p.length ≤ x+q →
        ∃ d, endpoint (U d) p = root (p.take x) := by
  choose U cut using fun i : Fin (q+1) => Mesh.drop_last_table (Input α) i.val
  refine ⟨U,fun p x pos le near => ?_⟩
  let d : Fin (q+1) := ⟨p.length-x,by omega⟩
  exact ⟨d,by rw [cut d _ (by unfold d;dsimp;omega),show p.length-d.val = x by
    unfold d;dsimp;omega]⟩

omit [Alphabet I] in
private theorem delay (read : Archives (A.lift Prod.fst) 2 c F) (q : ℕ) :
    ∃ B : Fin (q+1) × I → Machine α β, ∀ v,
      Guards.Safe (forecast F) v (fun _ => q) → Punctual A c B v := by
  obtain ⟨U,shift⟩ := shift (α := α) q
  refine ⟨fun z => (U z.1).comp (F z.2),fun v safe p sub s r pos paid => ?_⟩
  obtain ⟨x,le,late,i,hit⟩ := read p s r paid
  have lead := timely safe sub s le (by omega) hit
  let y := max x r
  have tick : x ≤ y := le_max_left ..
  have endAt : y ≤ p.length := max_le le (by omega)
  obtain ⟨d,eq⟩ := shift (p.take y) x (by omega) (by rw [List.length_take];omega)
    (by rw [List.length_take];unfold y;omega)
  rw [List.take_take,min_eq_left tick] at eq
  exact ⟨y,le_max_right ..,endAt,(d,i),(endpoint_comp eq (F i)).trans hit⟩

end Punctual

open Punctual in
/-- A single colouring works at all cuts, even if the colours of the
continuation are chosen adversarially. For a fixed word, independent
bits also work except for at most `K*n/2^q` of the assignments. -/
theorem punctual (h : A.IsUniformlyLocallySimulatable) :
    ∃ c > 0, ∃ (I : Type) (_ : Alphabet I) (G : Advice α (Input α)),
      G.causal ∧ (∀ w, (G w).map Prod.fst = w) ∧ ∀ q ≥ 8*Fintype.card I,
        ∃ B : Fin (q+1) × I → Machine α β, (∀ w, Punctual A c B (G w)) ∧
          ∀ w : Word α, ∃ E : Finset (Word Bool),
            E.card * 2^q ≤ Fintype.card I * (w.length+1) * 2^w.length ∧
            ∀ x, x.length = w.length → x ∉ E → Punctual A c B (w ⨂ x) := by
  have lift : (A.lift (Prod.fst : Input α → α)).IsUniformlyLocallySimulatable :=
    (letterwise_simulatable Prod.fst).comp h
  obtain ⟨c,pos,I,inst,F,read⟩ := archive lift 2
  obtain ⟨G,causal,erase,guard⟩ := Guards.causal (forecast F)
  refine ⟨c,pos,I,inst,G,causal,erase,fun q hq => ?_⟩
  obtain ⟨B,ok⟩ := delay read q
  refine ⟨B,fun w => ok _ fun j le t i hit => (guard w j le t i hit).trans
    (Nat.add_le_add_left hq t),fun w => ?_⟩
  obtain ⟨E,bound,clean⟩ := Guards.random_all (forecast F) w q
  exact ⟨E,bound,fun x len good => ok _ (clean x len good)⟩

end CellularAutomata.UniformLocal.Pace
