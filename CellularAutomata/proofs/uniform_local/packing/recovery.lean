import CellularAutomata.proofs.uniform_local.packing.candidates

/-!
# Verified reports, holes and exact reconstruction

The repair set is computed by checking the proposed answers, never by
testing confinement. Even a spurious report is useful if it passes.
The estimate counts extra columns after branching off a group's common
prefix. It is not a time bound for deploying the batch on a line.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Rectangle

variable {β : Type} [Alphabet β] (r : Rectangle) (T : Reader (Label β) β)
    (D H B : ℕ) (z : Fin 12) (C : Tests β)

def book (k : ℕ) : Finset (Word Bool) :=
  (Finset.univ : Finset (Fin k → Bool)).image List.ofFn

theorem mem_book {k : ℕ} {ds : Word Bool} : ds ∈ book k ↔ ds.length = k := by
  rw [book,Finset.mem_image]
  constructor
  · rintro ⟨b,_,rfl⟩
    exact List.length_ofFn
  rintro rfl
  exact ⟨_,Finset.mem_univ _,List.ofFn_getElem⟩

def checked := (r.pool T D H B z).filter fun e =>
  e.1.length = r.k ∧ e.2.length = r.L ∧
    (C (r.lane z)).accepts (r.query e.1 (e.2.map some))

def holes := book r.k \ (r.checked T D H B z C).image Prod.fst

def collect := r.checked T D H B z C ∪
  (r.holes T D H B z C).image fun ds => (ds,r.repair z ds C)

def expense :=
  (r.G+r.L)*(r.tickets T D H B).card +
    (r.G+r.L)*r.L*(r.holes T D H B z C).card

variable (A : Advice Unit β) (cl : A.rt_closed)

def Exact :=
  ∀ (r : Rectangle), r.Valid → ∀ (H B : ℕ) (z : Fin 12) (ds : Word Bool) (v : Word β),
    (ds,v) ∈ r.collect T D H B z C ↔ ds.length = r.k ∧ v = expected A r z ds

variable {r T D H B} {ds : Word Bool} {v : Word β}

private theorem valid_check (ok : r.Valid) :
    (ds,v) ∈ r.checked T D H B z (tests A cl) ↔
      (ds,v) ∈ r.pool T D H B z ∧ ds.length = r.k ∧ v = expected A r z ds := by
  rw [checked,Finset.mem_filter]
  refine and_congr_right fun _ => and_congr_right fun bits => ?_
  constructor
  · exact fun ⟨size,pass⟩ => (check A z cl ok bits size).mp pass
  rintro (rfl : v = _)
  exact ⟨expected_length ..,(check A z cl ok bits (expected_length ..)).mpr rfl⟩

theorem exact_collection (T : Reader (Label β) β) (D : ℕ) : Exact T D (tests A cl) A := by
  intro r ok H B z ds v
  rw [collect,Finset.mem_union,valid_check z A cl ok]
  constructor
  · rintro (⟨_,h⟩|recovered)
    · exact h
    obtain ⟨ds,miss,eq⟩ := Finset.mem_image.mp recovered
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have bits := mem_book.mp (Finset.mem_sdiff.mp miss).1
    exact ⟨bits,repaired A z cl ok bits⟩
  rintro ⟨bits,rfl⟩
  by_cases miss : ds ∈ r.holes T D H B z (tests A cl)
  · exact .inr (Finset.mem_image.mpr
      ⟨ds,miss,Prod.ext rfl (repaired A z cl ok bits)⟩)
  have yes : ds ∈ (r.checked T D H B z (tests A cl)).image Prod.fst := by
    by_contra no
    exact miss (Finset.mem_sdiff.mpr ⟨mem_book.mpr bits,no⟩)
  obtain ⟨⟨us,w⟩,hit,eq⟩ := Finset.mem_image.mp yes
  change us = ds at eq
  subst us
  obtain ⟨has,_,e⟩ := (valid_check z A cl ok).mp hit
  exact .inl ⟨e ▸ has,bits,rfl⟩

open Classical in
theorem missing (ok : r.Valid) (wide : D*B ≤ 2^r.k) :
    (r.holes T D H B z (tests A cl)).card ≤
      ((r.ask β).words.filter (fun x => ¬Available T (lifted A) D H r.G B x)).card := by
  apply Finset.card_le_card_of_injOn (r.raw (β := β)) _ (raw_injective r).injOn
  intro ds miss
  obtain ⟨word,no⟩ := Finset.mem_sdiff.mp miss
  have bits := mem_book.mp word
  refine Finset.mem_filter.mpr ⟨raw_mem bits,fun hit => no ?_⟩
  exact Finset.mem_image.mpr ⟨(ds,expected A r z ds),(valid_check z A cl ok).mpr
    ⟨candidate z ok bits wide hit,bits,rfl⟩,rfl⟩

structure Ready (r : Rectangle) (T : Reader (Label β) β) (D H B : ℕ) : Prop where
  valid : r.Valid
  band : H ≤ r.n ∧ r.n ≤ 2*H
  large : threshold T D (2^r.G) ≤ r.d
  positive : 0 < B
  room : scale D*B ≤ H
  wide : D*B ≤ 2^r.k
  paid : r.L*r.L ≤ 2^r.G

open Classical in
private theorem bill (ok : r.Ready T D H B) :
    r.expense T D H B z (tests A cl) ≤
      2*multiplicity T D*r.d + 2*((r.ask β).weight*((r.ask β).words.filter
        (fun x => ¬Available T (lifted A) D H (r.ask β).G B x)).card) := by
  have small : r.G+r.L ≤ 2*r.L := by have := ok.valid.group.2; omega
  have fits : 2^r.k*r.L ≤ r.d := by
    have left := ok.valid.left
    have right := ok.valid.right
    unfold width at left
    unfold stem at right
    omega
  unfold expense
  apply Nat.add_le_add
  · apply (Nat.mul_le_mul small (count r T D H B)).trans
    calc
      _ = 2*multiplicity T D*(2^r.k*r.L) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ fits
  rw [← Nat.mul_assoc 2]
  apply Nat.mul_le_mul _ (missing z A cl ok.valid ok.wide)
  apply (Nat.mul_le_mul_right r.L small).trans
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ok.paid

def Budget (T : Reader (Label β) β) (D : ℕ) (C : Tests β) (K : ℕ) :=
  ∀ (H : ℕ), 0 < H → ∀ (J : Finset ℕ) (a : ℕ → Rectangle) (B : ℕ → ℕ),
    (∀ n ∈ J, (a n).n = n ∧ (a n).Ready T D H (B n)) →
    ∑ n ∈ J, ∑ z : Fin 12, (a n).expense T D H (B n) z C ≤ K*(2*H+∑ n ∈ J, (a n).d)

theorem budget {K : ℕ} (paid : ReadoutBudget T (lifted A) D K) :
    Budget T D (tests A cl) (12*(2*multiplicity T D+2*K)) := by
  intro H pos J a B good
  have base := paid H pos J (trunk β H) name (fun n => (a n).ask β) B (by
    intro n hn
    obtain ⟨eq,ok⟩ := good n hn
    refine ⟨?_,ok.positive,ok.room⟩
    have assigned := fits ok.valid ok.band ok.large
    rwa [eq] at assigned)
  rw [Finset.sum_comm,Nat.mul_assoc]
  refine (Finset.sum_le_card_nsmul _ _ ((2*multiplicity T D+2*K)*(2*H+∑ n ∈ J, (a n).d))
    (fun z _ => ?_)).trans (by simp)
  apply (Finset.sum_le_sum (fun n hn => bill z A cl (good n hn).2)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Nat.add_mul,Nat.mul_assoc 2 K]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_left ..)) (Nat.mul_le_mul_left _ base)

/-- One table and twelve endpoint tests, all fixed independently of
the sizes and the number of jobs. The resulting sets are exact even
for jobs for which every packet has to be repaired. -/
theorem recovery (h : A.IsUniformlyLocallySimulatable) :
    ∃ (T : Reader (Label β) β) (D K : ℕ) (C : Tests β),
      T.Covers (lifted A).retainInput ∧ Bounds T D ∧ Exact T D C A ∧ Budget T D C K := by
  obtain ⟨U,D,K,cover,cost,paid⟩ := readout h (fun _ : Label β => ())
  exact ⟨U,D,_,tests A h.toRtClosed,cover,cost,exact_collection A h.toRtClosed U D,
    budget A h.toRtClosed paid⟩

end CellularAutomata.UniformLocal.Pace.Packing.Rectangle
