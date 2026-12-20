import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.List.Lex
import CellularAutomata.proofs.uniform_local.pace.counter
import CellularAutomata.proofs.uniform_local.pace.quantiles
import CellularAutomata.proofs.uniform_local.pace.voters

/-!
# A single prefix label for all continuations

Charge early predictions to distinct ray offsets, not distinct syntax
trees. Across a linear family of labels, the counter-prefix bound limits
the total number of early expressions to a quadratic. Hence one label
has few early offsets, regardless of which continuation comes next.
Threshold crossings in the resulting bank of histories give a bounded
menu. Neither the label nor the crossings use a search over suffixes.
-/

namespace CellularAutomata.UniformLocal.Pace.Ballot

open Visibility Diagonal Pace.Frame

variable {α β : Type} [Alphabet α] [Alphabet β] (T : Machine α β)

def reserve := 288*width T + 1

def cut (p : Word α) := p.length - reserve T

def options (k a g : ℕ) :=
  Finset.univ.image fun z : Fin k × Fin (2^g) => Counter.ink a g z.1 z.2

def colour (z : Term (Option (Output α β))) := (z.payload.map Prod.fst).map Prod.snd

def offsets (p : Word α) (b : Word Bool) :=
  (early T (Counter.part p (cut T p)) |>.filter fun z => colour z = b).image
    fun z => z.payload.length-1-z.height

def eligible (p : Word α) :=
  (options p.length (cut T p) (reserve T)).filter fun b => (offsets T p b).card ≤ p.length/24

def label (p : Word α) :=
  if h : (eligible T p).Nonempty then (eligible T p).min' h else []

def tagged (p : Word α) := p ⨂ label T p

private theorem capacity {k a g : ℕ} (len : a+g = k) (wide : 2*g+24 ≤ k) :
    k ≤ 2^a := by
  have bound := Nat.lt_two_pow_self (n := a-1)
  have eq : 2^a = 2^(a-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ a)]
  omega

theorem available (p : Word α) (wide : 2*reserve T+24 ≤ p.length) :
    label T p ∈ eligible T p := by
  let k := p.length
  let a := cut T p
  let g := reserve T
  let pool := early T (Counter.part p a)
  have len : a+g = k := by unfold a cut g k;omega
  have count : (options k a g).card = k*2^g := by
    rw [options,Finset.card_image_of_injective _ (Counter.distinct (capacity len wide)),
      Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have positive : 0 < k := by unfold k;omega
  have live : (options k a g).Nonempty := Finset.card_pos.mp
    (by rw [count];exact Nat.mul_pos positive (Nat.two_pow_pos _))
  have cost : pool.card ≤ (options k a g).card * (k/24) := by
    rw [count]
    have factor : 288*width T ≤ 2^g :=
      le_trans (by unfold g reserve;omega : 288*width T ≤ g) Nat.lt_two_pow_self.le
    calc
      _ ≤ (3*k)*(k*2*width T) :=
        (early_size (Counter.part p a) positive Counter.short).trans
          (Nat.mul_le_mul_right _ (Counter.size p a (by omega)))
      _ ≤ (3*k)*(48*(k/24)*2*width T) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (by unfold k;omega)))
      _ = k*(288*width T)*(k/24) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ factor)
  obtain ⟨b,hb,bound⟩ := Finset.exists_card_fiber_le_of_card_le_mul (f := colour) live cost
  have ok : (eligible T p).Nonempty :=
    ⟨b,Finset.mem_filter.mpr ⟨hb,Finset.card_image_le.trans bound⟩⟩
  rw [label,dite_eq_left ok]
  exact Finset.min'_mem _ _

theorem tag_spec (p : Word α) (wide : 2*reserve T+24 ≤ p.length) :
    (tagged T p).length = p.length ∧ (tagged T p).map Prod.fst = p ∧
    (tagged T p).map Prod.snd = label T p ∧
    ∀ r < cut T p, (tagged T p).take (r+1) ∈ Counter.part p (cut T p) := by
  have len : cut T p + reserve T = p.length := by unfold cut;omega
  obtain ⟨⟨i,h⟩,_,eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (available T p wide)).1
  have size : (label T p).length = p.length := by rw [← eq];simp [Counter.ink,len]
  refine ⟨by simp [tagged,size],List.map_fst_zip size.ge,List.map_snd_zip size.le,?_⟩
  intro r lt
  rw [tagged,← eq]
  exact Counter.covers i.isLt lt h

set_option synthInstance.maxSize 1024 in
theorem few (p : Word α) (wide : 2*reserve T+24 ≤ p.length) (y : Word (Output α β))
    (inside : p.length ≤ y.length) (raw : (y.take p.length).map Prod.fst = tagged T p) :
    (predicted y p.length (p.length/24) (early T (Counter.part p (cut T p)))).card ≤
      p.length/24 := by
  refine le_trans ?_ (Finset.mem_filter.mp (available T p wide)).2
  apply Finset.card_le_card_of_injOn Fin.val _ (Fin.val_injective.injOn)
  intro j hj
  obtain ⟨payload,_,key⟩ := Ray.decode_base (y := y)
    (show 2*j.val+1 ≤ p.length by omega) inside
  refine Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2,?_⟩,key⟩
  rw [colour,payload,raw,(tag_spec T p wide).2.2.1]

def loss := 192*(width T+1)*(reserve T+1)

private theorem room {k d : ℕ} (pos : 0 < d) (near : 2*loss T*d < k) :
    2*reserve T+24 ≤ k ∧ 12*(k/24)+loss T*d ≤ k ∧ 0 < loss T*d ∧
    (k+d-(k-reserve T))*((k+d)*2*width T) ≤ (k/24)*(loss T*d) := by
  have low : 192*(reserve T+1) ≤ loss T*d := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ pos)
    exact Nat.mul_le_mul_right _ (by omega)
  have small : d ≤ loss T*d := Nat.le_mul_of_pos_left _ (by unfold loss;positivity)
  rw [Nat.mul_assoc] at near
  refine ⟨by omega,by omega,by omega,?_⟩
  calc
    _ ≤ ((reserve T+1)*d)*(96*(k/24)*2*(width T+1)) := by
      have := Nat.le_mul_of_pos_right (reserve T) pos
      rw [Nat.succ_mul]
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.le_succ _))
    _ = _ := by unfold loss;ring

variable {T} {U : Machine α β} {A : Advice α β}

/-- One table on one labelled stem. For every nontrivial continuation
there are linearly many distinct physical times with a useful reading. -/
theorem dense {f : T.Slot → U.Slot} (inj : Function.Injective f)
    (restore : Restores T U f) (cover : T.Covers (A.lift Prod.fst).retainInput)
    (p s : Word α) (pos : 0 < s.length) (near : 2*loss T*s.length < p.length) :
    ∃ S : Finset ℕ, p.length ≤ 24*S.card*Fintype.card (Address U) ∧
      ∀ t ∈ S, t < p.length ∧ ∃ i : Address U,
        let x := (read U (tagged T p) (cut T p) t i).map Prod.snd
        x <+: A (p ++ s) ∧ p.length-loss T*s.length ≤ x.length := by
  obtain ⟨wide,space,positive,cost⟩ := room T pos near
  obtain ⟨len,raw,_,part⟩ := tag_spec T p wide
  let w := tagged T p ++ s.map (·,false)
  let y := (A.lift (Prod.fst : Input α → α)).retainInput w
  have size : w.length = p.length+s.length := by simp [w,len]
  have pre : tagged T p <+: w := List.prefix_append ..
  have all (r) (lt : r < cut T p) : w.take (r+1) ∈ Counter.part p (cut T p) := by
    unfold w
    rw [List.take_append_of_le_length (by unfold cut at lt;omega)]
    exact part r lt
  have full : p.length ≤ y.length := by rw [advice_len,size];omega
  have prefix_raw : (y.take p.length).map Prod.fst = tagged T p := by
    rw [List.map_take,Advice.retainInput_fst,← len]
    exact (List.prefix_iff_eq_take.mp pre).symm
  have out : y.map Prod.snd = A (p ++ s) := by
    rw [Advice.retainInput_snd]
    change A (w.map Prod.fst) = _
    simp [w,raw,Function.comp_def]
  have early_bound := few T p wide y full prefix_raw
  have mass_bound := mass (y := y) inj restore pre (show cut T p < (tagged T p).length by
    rw [len];unfold cut reserve;omega) _ all
    (cover w (List.ne_nil_of_length_pos (by omega))) space full positive (by rw [size];exact cost)
  refine ⟨supports U (tagged T p) (cut T p) (p.length-loss T*s.length) y,?_,?_⟩
  · rw [Nat.mul_assoc];omega
  intro t ht
  obtain ⟨mem,i,lo,sub⟩ := Finset.mem_filter.mp ht
  exact ⟨(Finset.mem_range.mp mem).trans_eq len,i,out ▸ sub.map Prod.snd,
    by rw [List.length_map];exact lo⟩

variable (T U)

def sites (k : ℕ) := Finset.range k ×ˢ (Finset.univ : Finset (Address U))

def vote (p : Word α) (z : ℕ × Address U) :=
  ((read U (tagged T p) (cut T p) z.1 z.2).map Prod.snd).take p.length

def scale := 48*Fintype.card (Address U)*Fintype.card (Address U)

def menu (A : Advice α β) (p : Word α) :=
  insert [] (insert (A p) (Quantiles.menu (sites U p.length) (vote T U p) (scale U)))

theorem size (A : Advice α β) (p : Word α) :
    (menu T U A p).card ≤ scale U*scale U+2 := by
  apply (Finset.card_insert_le ..).trans
  exact Nat.succ_le_succ ((Finset.card_insert_le ..).trans (Nat.succ_le_succ (Quantiles.size ..)))

theorem short (A : Advice α β) (p : Word α) (x : Word β) (hx : x ∈ menu T U A p) :
    x.length ≤ p.length := by
  rcases Finset.mem_insert.mp hx with rfl|mem
  · exact Nat.zero_le _
  rcases Finset.mem_insert.mp mem with rfl|inside
  · exact (advice_len ..).le
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp (Quantiles.voted _ _ _ inside)
  exact List.length_take_le ..

variable {T U}

theorem predict {f : T.Slot → U.Slot} (inj : Function.Injective f)
    (restore : Restores T U f) (cover : T.Covers (A.lift Prod.fst).retainInput) (p s : Word α) :
    ∃ x ∈ menu T U A p, x <+: A (p ++ s) ∧ p.length-2*loss T*s.length ≤ x.length := by
  by_cases empty : s = []
  · exact ⟨A p,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),by simp [empty],by simp⟩
  by_cases near : 2*loss T*s.length < p.length
  case neg => exact ⟨[],Finset.mem_insert_self ..,List.nil_prefix,by simp;omega⟩
  obtain ⟨S,many,ok⟩ := dense inj restore cover p s (List.length_pos_of_ne_nil empty) near
  let good := Quantiles.interval (sites U p.length) (vote T U p) (A (p ++ s))
    (p.length-2*loss T*s.length)
  have count : S.card ≤ good.card := by
    apply Finset.card_le_card_of_surjOn Prod.fst
    intro t ht
    obtain ⟨lt,i,pre,len⟩ := ok t ht
    exact ⟨(t,i),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr lt,Finset.mem_univ _⟩,(List.take_prefix ..).trans pre,by
        simp only [vote,List.length_take,Nat.mul_assoc];omega⟩,rfl⟩
  have live : 0 < (sites U p.length).card := by
    rw [sites,Finset.card_product,Finset.card_range,Finset.card_univ]
    exact Nat.mul_pos (by omega) Fintype.card_pos
  have heavy : 2*(sites U p.length).card ≤ scale U*good.card := by
    rw [sites,Finset.card_product,Finset.card_range,Finset.card_univ]
    calc
      _ ≤ 2*(24*S.card*Fintype.card (Address U)*Fintype.card (Address U)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ many)
      _ = scale U*S.card := by unfold scale;ring
      _ ≤ _ := Nat.mul_le_mul_left _ count
  obtain ⟨x,hx,pre,len⟩ := Quantiles.hit live heavy
  exact ⟨x,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx),pre,len⟩

theorem of_uniform (uniform : A.IsUniformlyLocallySimulatable) :
    ∃ T U : Machine α β, ∀ p s, ∃ x ∈ menu T U A p,
      x <+: A (p ++ s) ∧ p.length-2*loss T*s.length ≤ x.length := by
  obtain ⟨P,ok⟩ := uniform (Input α) Prod.fst Bool
  obtain ⟨T,cover⟩ := P.cover ok
  obtain ⟨U,f,inj,restore⟩ := Retime.registers T
  exact ⟨T,U,predict inj restore cover⟩

end CellularAutomata.UniformLocal.Pace.Ballot
