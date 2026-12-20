import CellularAutomata.proofs.advice_theory.chunks.indexed.commands
import CellularAutomata.proofs.advice_theory.chunks.indexed.smooth

/-!
# Compiling searchable prefix menus under binary collapse

Enumerate only the final smoothed menu. Its clock supplies the start
address of each command block, including when there is a long deletion
between consecutive prefixes. Replay supplies the append-only links.
-/

namespace CellularAutomata.Indexed

open Chunks.Replay Advice.Smoothing

set_option linter.concreteInstances false
set_option synthInstance.maxSize 2048

variable {α β : Type} [Alphabet α] [Alphabet β] {m : Source α β}
    {A : Advice α β} {c : ℕ}

namespace Family

variable [Collapsed]

private theorem slots (h : Family m.menu) :
    ∃ raw : Word α → Fin (m.width+1) → Word β, (∀ i, Row fun w => raw w i) ∧
      (∀ w, ∀ x ∈ m.smooth w, ∃ i, raw w i = x) ∧ ∀ w i, raw w i ∈ m.smooth w := by
  have search : Search m.smooth := h.smooth Row.input
  have short := m.short_smooth
  have size (w) : (m.smooth w).card ≤ m.width+1 := Nat.le_succ_of_le (m.size_smooth w)
  let _ : LinearOrder β := LinearOrder.lift' _ (Fintype.equivFin β).injective
  obtain ⟨f,rows,hit,mem⟩ := search.enumerate Qty.len short _ size
  exact ⟨fun w i => f i w,rows,hit,fun w i =>
    (mem w i).elim id fun eq => by simpa only [eq] using m.empty w⟩

theorem observable (h : Family m.menu) (speed : m.speed = c+1) (predict : Predicts A c m.menu) :
    A.HasObservableMenuAt c := by
  obtain ⟨raw,rows,hit,mem⟩ := h.slots
  have first (i) : raw [] i = [] :=
    List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (m.short_smooth [] _ (mem [] i)))
  let block := fun p q => Commands.block (m.clock q - m.clock p) (raw p) (raw q)
  have length (w : Word α) : (stream block w).length = m.clock w + 2*w.length := by
    induction w using List.reverseRecOn with
    | nil => simp;symm;simpa using m.clock_bound []
    | append_singleton w a ih =>
      rw [stream.snoc,List.length_append,ih,Commands.length,List.length_append,
        List.length_singleton]
      have := (m.clock_step w a).1
      omega
  have cost : Qty fun w => (stream block w).length :=
    ((h.clock Row.input).add (Qty.len.mul 2)).congr fun w _ => (length w).symm
  have code : Row (stream block) := stream.row block cost fun v u =>
    Commands.row (u := fun w => raw _) (v := fun w => raw _)
      ((h.clock u).sub (h.clock v))
      (fun j => (rows j).comp_empty (first j) v) (fun j => (rows j).comp_empty (first j) u)
  refine Linker.observable Fact.out raw (fun w => ⟨hit _ _ (m.empty w),fun s => ?_⟩)
    first (stream block) (stream.nil _) (fun p a => ?_) (fun _ => code.read)
  · obtain ⟨x,hx,pre,len⟩ := Source.preserves speed predict w s
    obtain ⟨i,rfl⟩ := hit _ _ hx
    exact ⟨i,pre,len⟩
  refine ⟨Commands.steps (m.clock (p ++ [a])-m.clock p) (raw p) (raw (p ++ [a])),?_,
    Commands.perform fun i => ?_⟩
  · rw [stream.snoc]
    exact (List.append_assoc ..).symm
  obtain ⟨y,hy,e⟩ := Source.edit (mem (p ++ [a]) i)
  obtain ⟨j,rfl⟩ := hit _ _ hy
  exact ⟨j,e⟩

end Family

theorem chunked_of_family (collapse : ℒ (CA_rt Bool) = ℒ (CA_lt Bool))
    (cl : A.rt_closed) {K : ℕ} {M : Word α → Finset (Word β)}
    (size : ∀ w, (M w).card ≤ K) (predict : Predicts A c M) (h : Family M) :
    A.IsChunkedAt c := by
  let _ : Collapsed := ⟨collapse⟩
  have norm : Family (normalize c size).menu := by
    intro X _ p v
    exact ((h v).image (f := fun w => List.take (p w).length) fun π x =>
      x.take (v.lift π).length).insert Row.empty
  exact (norm.observable rfl (predict.normalized size)).chunked cl

end CellularAutomata.Indexed
