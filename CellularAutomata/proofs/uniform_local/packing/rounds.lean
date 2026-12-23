import CellularAutomata.proofs.uniform_local.packing.singles

/-!
# Total running time of the loaded lines

Count every tick of every run, even allowing the twelve possible
observer alignments to run serially. This clock does not include
printing tapes, updating the pages or rearranging the answers.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Batch

open Rectangle

variable {β : Type} [Alphabet β] (b : Batch) (P : Kit β)

noncomputable def rounds :=
  b.deadline (b.singles P) + ∑ i : Fin 11, ∑ z : Fin 12, 12*(
    b.deadline (b.extract P i) +
    b.deadline (b.trials P i (b.proposals P i z)) +
    b.deadline (b.trials P i (b.fixes P i z)))

def factor (β : Type) [Alphabet β] := 8+3*Fintype.card β

def allowance (n : ℕ) := factor β * (P.price b.H n (b.d n) + b.d n)

variable {b P} {A : Advice Unit β} {B n : ℕ} (i : Fin 11) (z : Fin 12)
  (jobs : b.Fits) (correct : P.Correct A) (job : n ∈ b.large P)

include job in
private theorem price :
    let r := b.frame P i n
    r.layout P.a + r.expense P.T P.D b.H (epoch r.L) z P.C ≤ P.price b.H n (b.d n) := by
  have big := (Finset.mem_filter.mp job).2
  let s := shape P.a n (b.d n)
  rw [Kit.price]
  apply Nat.add_le_add
  · unfold Kit.fixed
    dsimp only
    rw [ite_eq_left big]
    exact (Nat.le_mul_of_pos_left (s.layout P.a) (by decide : 0 < 11)).trans
      (Nat.le_add_left ..)
  apply le_trans _ (Finset.single_le_sum (f := P.checks b.H n (b.d n))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  rw [Kit.checks]
  dsimp only
  rw [ite_eq_left big]
  exact Finset.single_le_sum
    (f := fun k => (s.slice i).expense P.T P.D b.H (epoch s.L) k P.C)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)

include jobs correct in
private theorem singles_bill (mem : n ∈ b.jobs) : (b.probes P n).size ≤ b.allowance P n := by
  have small : b.tail P n*b.tail P n ≤ P.fixed n (b.d n) := by
    simp only [tail,Kit.fixed]
    split <;> omega
  have sizes := probes_size jobs correct mem
  unfold allowance factor Kit.price
  rw [Nat.add_mul]
  omega

include jobs correct job

private theorem extract_bill :
    (Extract.script (b.frame P i n) β P.a).size ≤ b.allowance P n := by
  have x := Extract.size (valid i jobs correct job) β P.a
  have paid := price i 0 job
  unfold allowance factor
  rw [Nat.add_mul]
  omega

private theorem verify_bill :
    (Trial.fan (b.frame P i n) (b.proposals P i z n) P.a).size ≤ b.allowance P n := by
  let r := b.frame P i n
  have ok := valid i jobs correct job
  have good : ∀ e ∈ b.proposals P i z n, Trial.Good r e := by
    intro e mem
    rw [proposals,← List.mem_toFinset,Trial.proposals_set] at mem
    exact Trial.checks_good _ _ mem
  have bound := Trial.size ok good P.a
  have few : (b.proposals P i z n).length ≤ (r.tickets P.T P.D b.H (epoch r.L)).card := by
    rw [proposals,Trial.proposals,List.length_map]
    apply (List.length_filter_le ..).trans
    rw [seen,List.length_map,Extract.roster_size _ _ _ ok]
  have cost := Nat.mul_le_mul_left (3*(r.G+r.L)) few
  have both := bound.trans (Nat.add_le_add_left cost _)
  rw [Nat.mul_assoc] at both
  have paid := price i z job
  dsimp only [expense] at paid
  unfold r at *
  unfold allowance factor
  rw [Nat.add_mul]
  omega

private theorem repair_bill :
    (Trial.fan (b.frame P i n) (b.fixes P i z n) P.a).size ≤ b.allowance P n := by
  let r := b.frame P i n
  have bits := subset (b := b) (P := P) (n := n) i z
  have good : ∀ e ∈ b.fixes P i z n, Trial.Good r e := by
    intro e mem
    rw [fixes,← List.mem_toFinset,Trial.masks_set _ bits] at mem
    exact Trial.repairs_good bits _ mem
  refine (Trial.size (valid i jobs correct job) good P.a).trans ?_
  rw [fixes,Trial.masks_length _ bits,miss_eq i z jobs correct job]
  have paid := price i z job
  dsimp only [expense] at paid
  unfold allowance factor
  rw [Nat.add_mul]
  apply Nat.add_le_add (by omega)
  rw [show ∀ h, 3*(r.G+r.L)*(h*(r.L*Fintype.card β)) =
      3*Fintype.card β*((r.G+r.L)*r.L*h) from fun _ => by ring]
  exact Nat.mul_le_mul_left _ (by unfold r; omega)

omit job

def clock (β : Type) [Alphabet β] (B : ℕ) := 6+factor β*(B+1)

omit correct in
private theorem trunk_time {α : Type} (a : α) {s : Finset ℕ} (sub : s ⊆ b.jobs)
    (f : ℕ → Script α) (size : ∀ n ∈ s, (f n).size ≤ b.allowance P n)
    (pos : 0 < b.H) (bill : P.Linear B) :
    b.deadline (Script.trunk a s b.start f (2*b.H)) ≤
      clock β B*(2*b.H+∑ n ∈ b.jobs, b.d n) := by
  have count : s.card ≤ 2*b.H := by
    have small : s ⊆ Finset.Icc 1 (2*b.H) := by
      intro n hn
      have h := jobs _ (sub hn)
      exact Finset.mem_Icc.mpr ⟨by omega,h.2.1⟩
    simpa using Finset.card_le_card small
  have paid := (Finset.sum_le_sum size).trans
    (Finset.sum_le_sum_of_subset (f := b.allowance P) sub)
  simp only [allowance,← Finset.mul_sum,Finset.sum_add_distrib] at paid
  have enough : (∑ n ∈ b.jobs, P.price b.H n (b.d n)) + (∑ n ∈ b.jobs, b.d n) ≤
      (B+1)*(2*b.H+∑ n ∈ b.jobs, b.d n) := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add (bill _ pos _ _ jobs) (Nat.le_add_left ..)
  have bound := paid.trans (Nat.mul_le_mul_left _ enough)
  rw [deadline,Script.space a (fun n hn => starts jobs n (sub hn)),Finset.sum_add_distrib,
    Finset.sum_const,smul_eq_mul,Nat.mul_one,clock,Nat.add_mul,Nat.mul_assoc]
  omega

theorem linear (pos : 0 < b.H) (bill : P.Linear B) :
    b.rounds P ≤ (1+11*12*(12*3))*clock β B*(2*b.H+∑ n ∈ b.jobs, b.d n) := by
  let t := clock β B*(2*b.H+∑ n ∈ b.jobs, b.d n)
  have singles : b.deadline (b.singles P) ≤ t := trunk_time jobs false (Finset.Subset.refl _)
    _ (fun _ => singles_bill jobs correct) pos bill
  have sub : b.large P ⊆ b.jobs := Finset.filter_subset ..
  have run (j : Fin 11) (k : Fin 12) :
      12*(b.deadline (b.extract P j) +
        b.deadline (b.trials P j (b.proposals P j k)) +
        b.deadline (b.trials P j (b.fixes P j k))) ≤ 12*(3*t) := by
    have x : b.deadline (b.extract P j) ≤ t :=
      trunk_time jobs _ sub _ (fun _ => extract_bill j jobs correct) pos bill
    have y : b.deadline (b.trials P j (b.proposals P j k)) ≤ t :=
      trunk_time jobs _ sub _ (fun _ => verify_bill j k jobs correct) pos bill
    have z : b.deadline (b.trials P j (b.fixes P j k)) ≤ t :=
      trunk_time jobs _ sub _ (fun _ => repair_bill j k jobs correct) pos bill
    omega
  rw [rounds,Nat.mul_assoc]
  refine (Nat.add_le_add singles
    (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => run j k)).trans ?_
  change _ ≤ _*t
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  omega

omit jobs correct in
theorem runs (h : A.IsUniformlyLocallySimulatable) :
    ∃ (P : Kit β) (C : ℕ), ∀ b : Batch, 0 < b.H → b.Fits →
      b.rounds P ≤ C*(2*b.H+∑ n ∈ b.jobs, b.d n) ∧
      ∀ n ∈ b.jobs, b.word P n = ((answer A n).drop (b.start n)).map some := by
  obtain ⟨P,K,ok,bill⟩ := Kit.exists_correct A h
  exact ⟨P,_,fun b pos fits =>
    ⟨linear fits ok pos (Kit.linear ok bill),fun _ => word_eq fits ok⟩⟩

end CellularAutomata.UniformLocal.Pace.Packing.Batch
