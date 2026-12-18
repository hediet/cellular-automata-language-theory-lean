import CellularAutomata.proofs.advice_theory.chunks.edits
import CellularAutomata.proofs.uniform_local.pace.registers

/-!
# Splicing answers at prefix cuts

At each cut commit the still unwritten suffix of the answer on the
**whole prefix**. The last position is always a cut. This is different
from restarting on a field: the machine can see all the earlier fields.

Clip each prediction to the current input length before dropping the
committed positions. Otherwise an overlong prediction could have to
write an unbounded string on the very first step after a cut.
-/

namespace CellularAutomata

open MenuTests UniformLocal.Readers

variable {α β I : Type} {A : Advice α β} {L : Language α} {c : ℕ}

namespace Chunks.Splice

open Classical in
noncomputable def edge (L : Language α) : Word α → ℕ :=
  List.reverseRec (motive := fun _ => ℕ) 0
    (fun p a n => if p ++ [a] ∈ L then p.length+1 else n)

open Classical in
noncomputable def saved (A : Advice α β) (L : Language α) : Word α → Word β :=
  List.reverseRec (motive := fun _ => Word β) [] (fun p a u =>
    if p ++ [a] ∈ L then u ++ (A (p ++ [a])).drop (edge L p) else u)

open Classical in
theorem edge_snoc (L : Language α) (p : Word α) (a : α) :
    edge L (p ++ [a]) = if p ++ [a] ∈ L then p.length+1 else edge L p := by
  simp only [edge,List.reverseRec_concat]

open Classical in
theorem saved_snoc (A : Advice α β) (L : Language α) (p : Word α) (a : α) :
    saved A L (p ++ [a]) = if p ++ [a] ∈ L then saved A L p ++
      (A (p ++ [a])).drop (edge L p) else saved A L p := by
  simp only [saved,List.reverseRec_concat]

theorem bounds (L : Language α) (w : Word α) :
    edge L w ≤ w.length ∧ ∀ p, p <+: w → p ∈ L → p.length ≤ edge L w := by
  induction w using List.reverseRecOn with
  | nil => simp [edge]
  | append_singleton p a ih =>
    rw [edge_snoc]
    split
    · exact ⟨by simp,fun q pre _ => by simpa using pre.length_le⟩
    next no =>
      refine ⟨ih.1.trans (List.prefix_append ..).length_le,fun q pre yes => ih.2 q ?_ yes⟩
      have ne : q ≠ p ++ [a] := by rintro rfl;contradiction
      have lt := lt_of_le_of_ne pre.length_le (fun eq => ne (pre.eq_of_length eq))
      exact List.prefix_of_prefix_length_le pre (List.prefix_append ..) (by simp at lt;omega)

theorem size (A : Advice α β) (L : Language α) (w : Word α) :
    (saved A L w).length = edge L w := by
  induction w using List.reverseRecOn with
  | nil => simp [saved,edge]
  | append_singleton p a ih =>
    rw [saved_snoc,edge_snoc]
    have := (bounds L p).1
    split <;> simp [ih]
    omega

private theorem earlier (A : Advice α β) (L : Language α) (w : Word α) (i : ℕ)
    (hi : i < edge L w) :
    ∃ p, p <+: w ∧ i < p.length ∧ p ∈ L ∧
      (∀ q, q <+: w → i < q.length → q ∈ L → p.length ≤ q.length) ∧
      (saved A L w)[i]? = (A p)[i]? := by
  induction w using List.reverseRecOn with
  | nil => simp [edge] at hi
  | append_singleton p a ih =>
    have small (q : Word α) (pre : q <+: p ++ [a]) (lt : q.length < p.length+1) :
        q <+: p := List.prefix_of_prefix_length_le pre (List.prefix_append ..) (by omega)
    rw [edge_snoc] at hi
    rw [saved_snoc]
    by_cases old : i < edge L p
    · obtain ⟨v,sub,lo,yes,first,eq⟩ := ih old
      refine ⟨v,sub.trans (List.prefix_append ..),lo,yes,fun q pre h hit => ?_,?_⟩
      · by_cases lt : q.length < p.length+1
        · exact first q (small q pre lt) h hit
        exact sub.length_le.trans (by omega)
      split
      · rw [List.getElem?_append_left (by rwa [size]),eq]
      exact eq
    split at hi
    next yes =>
      refine ⟨_,List.prefix_rfl,by simpa using hi,yes,fun q pre h hit => ?_,?_⟩
      · by_contra! lt
        exact old (h.trans_le ((bounds L p).2 q (small q pre (by simpa using lt)) hit))
      rw [ite_eq_left yes,List.getElem?_append_right (by rw [size];omega),size,
        List.getElem?_drop,Nat.add_sub_of_le (not_lt.mp old)]
    contradiction

end Chunks.Splice

open Chunks.Splice

/-- At position `i`, use the answer on the first prefix in `L` containing
`i`, falling back to the full word when no such prefix exists. -/
noncomputable def Advice.splice (A : Advice α β) (L : Language α) : Advice α β where
  f w := saved A L w ++ (A w).drop (edge L w)
  len w := by
    rw [List.length_append,size,List.length_drop,advice_len,Nat.add_sub_of_le (bounds L w).1]

theorem Advice.splice_source (A : Advice α β) (L : Language α) {w : Word α} {i : ℕ}
    (hi : i < w.length) :
    ∃ p, p <+: w ∧ i < p.length ∧ (p ∈ L ∨ p = w) ∧
      (∀ q, q <+: w → i < q.length → q ∈ L → p.length ≤ q.length) ∧
      (A.splice L w)[i]? = (A p)[i]? := by
  by_cases old : i < edge L w
  · obtain ⟨p,pre,lo,yes,first,eq⟩ := earlier A L w i old
    refine ⟨_,pre,lo,.inl yes,first,?_⟩
    simp only [splice,List.getElem?_append_left (show i < (saved A L w).length by rwa [size]),eq]
  refine ⟨w,List.prefix_rfl,hi,.inr rfl,fun q pre lt hit =>
    (old (lt.trans_le ((bounds L w).2 q pre hit))).elim,?_⟩
  simp only [splice,List.getElem?_append_right (show (saved A L w).length ≤ i by rw [size];omega),
    size,List.getElem?_drop,Nat.add_sub_of_le (not_lt.mp old)]

namespace Chunks.Splice

open Advice.MenuLinks CellAutomaton PrefixStableProof

theorem view {P : Word α → Prop} [DecidablePred P] (h : Test P) :
    View (fun p a => decide (P (p ++ [a]))) := by
  obtain ⟨C,t⟩ := h
  refine ⟨_,inferInstance,C.toCellAutomaton,id,fun p a => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [id,decide_eq_true_eq,← t,← trace_L]
  simp

variable [Alphabet α]

private theorem clocks (rt : L ∈ ℒ (CA_rt α)) :
    Guess (fun w : Word α => List.replicate w.length ()) ∧
    Guess (fun w => List.replicate (edge L w) ()) := by
  classical
  let step := fun (cut i : Bool) => if cut || i then (true,[()]) else (false,[])
  let P : Player α Unit := ⟨Bool,_,(view (Test.iff_rt.mpr rt)).map step⟩
  have run (w : Word α) (i : Bool) :
      P.val w i = List.replicate (if i then w.length else edge L w) () := by
    induction w using List.reverseRecOn generalizing i with
    | nil => simp [edge]
    | append_singleton p a ih =>
      rw [P.snoc,ih,edge_snoc]
      by_cases hit : p ++ [a] ∈ L <;> cases i <;>
        simp [P,step,hit,List.replicate_succ']
  exact ⟨by simpa only [run,ite_true] using P.guess true,
    by simpa only [run,Bool.false_eq_true,ite_false] using P.guess false⟩

private theorem length_le {g : Word α → Word β} {n : Word α → ℕ}
    (x : Guess g) (y : Guess fun w => List.replicate (n w) ()) (k : ℕ) :
    Test fun w => (g w).length + k ≤ n w := by
  obtain ⟨X,_,T,f,h⟩ := x
  obtain ⟨Y,_,U,d,e⟩ := y
  let u := fun a : X × Y => (f a.1).map fun _ => ()
  have t := (Test.prefixAppend u (fun a => d a.2) (List.replicate k ())).read
    (two_stage_is_rt_closed (zip_two_stage T U))
  refine t.congr fun w => ?_
  dsimp only [u]
  rw [zip_spec,← List.flatMap_map Prod.snd d,List.map_snd_zip (by simp),e,
    ← List.flatMap_map Prod.fst (fun a => (f a).map (fun _ => ())),
    List.map_fst_zip (by simp),← List.map_flatMap,h,List.map_const',
    List.replicate_append_replicate]
  simp [List.prefix_replicate_iff]

private theorem gap {g : Word α → Word β} {n : Word α → ℕ}
    (x : Guess g) (y : Guess fun w => List.replicate (n w) ()) (b : ℕ) :
    View fun p (_ : α) => min b (n p - (g p).length) := by
  let code := fun w => (⟨min b (n w - (g w).length),by omega⟩ : Fin (b+1))
  have check (i : Fin (b+1)) : Test fun w => code w = i := by
    have lower : Test fun w => i.val ≤ n w - (g w).length := by
      by_cases h : i.val = 0
      · exact (Test.fold (fun (_ : Unit) (_ : α) => ()) () (fun _ => True)).congr
          fun w => by simp [h]
      exact (length_le x y i.val).congr fun w => by omega
    by_cases h : i.val = b
    · exact lower.congr fun w => by rw [Fin.ext_iff];dsimp [code];omega
    exact (lower.conj (length_le x y (i.val+1)).neg).congr fun w => by
      rw [Fin.ext_iff];dsimp [code];omega
  have bits : View (fun p a i => decide (code (p ++ [a]) = i)) :=
    View.all fun i => view (check i)
  have read : View (fun p a => code (p ++ [a])) := by
    simpa only [first_true_or_default_spec] using bits.map first_true_or_default
  exact (View.delay code read).map Fin.val

private theorem last_bit :
    ∃ f : Word α → Word Bool, Guess f ∧ ∀ p a i, (f (p ++ [a]))[i]? = some true ↔ i = p.length := by
  let P : Player α Bool :=
    ⟨Bool,_,View.letter.map fun _ (i : Bool) => (false,[i])⟩
  have raw (p : Word α) : P.val p false = List.replicate p.length false := by
    induction p using List.reverseRecOn with
    | nil => simp
    | append_singleton p a ih =>
      rw [P.snoc]
      change P.val p false ++ [false] = _
      simp [ih,List.replicate_succ']
  refine ⟨_,P.guess true,fun p a i => ?_⟩
  rw [P.snoc]
  change (P.val p false ++ [true])[i]? = some true ↔ _
  rw [raw]
  by_cases h : i < p.length
  · simp [List.getElem?_append_left (by simpa using h : i < (List.replicate p.length false).length),
      h,h.ne]
  rw [List.getElem?_append_right (by simp;omega),List.length_replicate]
  cases eq : i-p.length <;> simp <;> omega

variable [Alphabet β]

private theorem aligned {g : Word α → Word β} (x : Guess g) :
    View fun p a => ((g (p ++ [a]))[p.length]?).getD default := by
  classical
  obtain ⟨f,code,atEnd⟩ := last_bit (α := α)
  obtain ⟨X,_,T,d,eq⟩ := x
  have bits : View (fun p a b => decide (((g (p ++ [a]))[p.length]?).getD default = b)) := by
    apply View.all
    intro b
    let out := fun y => (d y).map fun z => decide (z = b)
    have r : Guess (fun w => (g w).map fun z => decide (z = b)) :=
      ⟨_,_,T,out,fun w => by dsimp only;rw [← eq,List.map_flatMap]⟩
    let R := fun l s : Option Bool => s = some true → l.getD (decide (default = b)) = true
    have h := view (Test.iff_rt.mpr (r.compare_rt code R (by simp [R])))
    convert h using 1
    funext p a
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,R,atEnd,forall_eq,List.getElem?_map]
    cases (g (p ++ [a]))[p.length]? <;> simp
  simpa only [first_true_or_default_spec] using bits.map first_true_or_default

private def piece (z : Piece β c) (past : Bool) (b : β) (left right : ℕ) : Piece β c :=
  if past then ⟨[b],by simp⟩ else ⟨(z.val.take (right+1)).drop left,by
    rw [List.length_drop,List.length_take];have := z.property;omega⟩

private theorem append (u : Word β) (z : Piece β c) (n m : ℕ) (le : m ≤ n) :
    ((u ++ z.val).take (n+1)).drop m =
      (u.take n).drop m ++
      (piece z (decide (n < u.length)) (((u ++ z.val)[n]?).getD default)
        (min (c+1) (m-u.length)) (min (c+1) (n-u.length))).val := by
  by_cases h : n < u.length
  · rw [List.take_append_of_le_length h,List.getElem?_append_left h,
      List.getElem?_eq_getElem h,List.take_succ_eq_append_getElem h,
      List.drop_append_of_le_length (by rw [List.length_take];omega)]
    simp [piece,h]
  rw [List.take_append,List.take_of_length_le (by omega : u.length ≤ n+1),
    List.take_of_length_le (by omega : u.length ≤ n)]
  simp only [piece,h,decide_false,Bool.false_eq_true,ite_false]
  have lim := z.property
  have take : z.val.take (min (c+1) (n-u.length)+1) = z.val.take (n+1-u.length) := by
    apply List.ext_getElem (by simp;omega)
    intros;rw [List.getElem_take,List.getElem_take]
  rw [take,List.drop_append]
  by_cases lo : m-u.length ≤ c+1
  · rw [min_eq_right lo]
  rw [min_eq_left (by omega),List.drop_of_length_le (by rw [List.length_take];omega :
    (z.val.take (n+1-u.length)).length ≤ m-u.length),
    List.drop_of_length_le ((List.length_take_le' ..).trans lim)]

attribute [local instance] pieceAlphabet

variable [Alphabet I]

private theorem rows (A : Advice α β) (u : Word α → I → Word β)
    (start : ∀ i, u [] i = []) (cmd : Word α → α → I → I × Piece β c) (seen : View cmd)
    (step : ∀ p a i, u (p ++ [a]) i = u p (cmd p a i).1 ++ (cmd p a i).2.val) (i : I) :
    GuessAt (fun w => u w i) c := by
  obtain ⟨X,fin,C,d,read⟩ := seen
  refine Advice.guesses_of_updates start (C.final_output_probe A) C
    (fun w => (C.final_output_probe_disclosure A w).symm) ?_ i
  intro b j
  refine ⟨(d b j).1,_,(d b j).2.property,fun p a eq => ?_⟩
  have hit : C.trace (p ++ [a]) p.length = b := by
    simpa [CArtTransducer.final_output_probe] using eq
  rw [step,← read,hit]

private noncomputable def adjust (L : Language α) (u : Word α → I → Word β) (c : ℕ)
    (p : Word α) (a : α) (r : I × I × Piece β c) :=
  let old := (u p r.2.1).length
  piece r.2.2 (decide (p.length < old)) (((u (p ++ [a]) r.1)[p.length]?).getD default)
    (min (c+1) (edge L p - old)) (min (c+1) (p.length - old))

private theorem visible {u : Word α → I → Word β}
    (guess : ∀ i, Guess (fun w => u w i)) (rt : L ∈ ℒ (CA_rt α)) (c : ℕ) :
    View (adjust L u c) := by
  obtain ⟨full,frozen⟩ := clocks rt
  apply View.all
  rintro ⟨i,j,z⟩
  have past : Test fun p => p.length < (u p j).length :=
    (length_le (guess j) full 0).neg.congr fun p => by simp
  have bit := View.delay (fun p => decide (p.length < (u p j).length)) (view past)
  exact ((bit.pair (aligned (guess i)) (piece z)).pair (gap (guess j) frozen (c+1))
    (fun f l => f l)).pair (gap (guess j) full (c+1)) (fun f r => f r)

private theorem splice (h : A.IsChunkedAt c) (rt : L ∈ ℒ (CA_rt α)) :
    (A.splice L).IsChunkedAt c := by
  classical
  obtain ⟨I,inst,last,u,X,fin,C,move,empty,done,step⟩ := h.table
  let raw := fun p a => move ((C.final_output_probe A).value (p ++ [a]))
  have seen : View raw :=
    ⟨_,fin,C,move,fun p a => by simp [raw,CArtTransducer.final_output_probe]⟩
  have guess (i) := (rows A u empty raw seen step i).guess
  let choose := fun (cut : Bool) (d : I → I × Piece β c) (i : I) =>
    let k := if cut then last else i
    (k,d k)
  let cmd := fun p a i =>
    let r := choose (decide (p ++ [a] ∈ L)) (raw p a) i
    (r.2.1,adjust L u c p a r)
  have read : View cmd := ((view (Test.iff_rt.mpr rt)).pair seen choose).pair
    (visible guess rt c) fun f g i => ((f i).2.1,g (f i))
  let v := fun w i => saved A L w ++ ((u w i).take w.length).drop (edge L w)
  have next (p a i) : v (p ++ [a]) i = v p (cmd p a i).1 ++ (cmd p a i).2.val := by
    have grow (k : I) :
        saved A L p ++ ((u (p ++ [a]) k).take (p.length+1)).drop (edge L p) =
        v p (raw p a k).1 ++ (adjust L u c p a (k,raw p a k)).val := by
      have s : u (p ++ [a]) k = u p (raw p a k).1 ++ (raw p a k).2.val := step p a k
      dsimp only [v,adjust]
      rw [s,append _ _ _ _ (bounds L p).1,List.append_assoc]
    by_cases yes : p ++ [a] ∈ L
    · have eq := grow last
      rw [done,List.take_of_length_le (by simp)] at eq
      simp only [v,saved_snoc,edge_snoc,yes,ite_true,List.length_append,List.length_singleton,
        List.drop_of_length_le (List.length_take_le ..),List.append_nil,cmd,choose,decide_true]
      exact eq
    simp only [v,saved_snoc,edge_snoc,yes,ite_false,List.length_append,List.length_singleton,
      cmd,choose,decide_false,Bool.false_eq_true]
    exact grow i
  have correct : (fun w => v w last) = (A.splice L).f := by
    funext w
    simp [v,done,Advice.splice,List.take_of_length_le (show (A w).length ≤ w.length by simp)]
  have run := rows A v (by simp [v,saved]) cmd read next last
  rwa [correct] at run

end Chunks.Splice

theorem Advice.IsChunkedAt.splice [Alphabet α] [Alphabet β] (h : A.IsChunkedAt c)
    (rt : L ∈ ℒ (CA_rt α)) : (A.splice L).IsChunkedAt c := Chunks.Splice.splice h rt

theorem Advice.IsChunked.splice [Alphabet α] [Alphabet β] (h : A.IsChunked)
    (rt : L ∈ ℒ (CA_rt α)) : (A.splice L).IsChunked := by
  obtain ⟨c,code⟩ := Advice.isChunked_iff_exists_chunkedAt.mp h
  exact (code.splice rt).chunked

end CellularAutomata
