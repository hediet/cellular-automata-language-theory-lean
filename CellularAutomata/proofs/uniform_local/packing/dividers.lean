import CellularAutomata.proofs.uniform_local.packing.station
import CellularAutomata.proofs.uniform_local.packing.sizes

/-!
# Independent epoch clocks from a common input

Insert a binary divider on the child track only. A divider passes
the first, third, ... pulses, including row zero. It forwards the
two ordinary columns without change. No epoch information is live
before the last `G` letters, so all jobs can share the same source.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

open Station (pulse)

namespace Pipe

variable {α S X : Type} (P : Pipe α S (Bool × X))

def timed : Pipe (Option α) (S × Bool) (Bool × X) where
  seed := (P.seed,false)
  send a s x :=
    match a with
    | some y =>
      let next := P.send y s.1 x
      ((next.1,false),next.2)
    | none => ((P.seed,if x.1 then !s.2 else s.2),(x.1 && !s.2,x.2))

theorem plain (u : Trace (Bool × X)) (w : Word α) :
    P.timed.scan u (w.map some) = P.scan u w := by
  have one (a : α) (v : Trace (Bool × X)) : P.timed.feed v (some a) = P.feed v a := by
    have eq (t : ℕ) : P.timed.run (some a) v t =
        (((P.run a v t).1,false),(P.run a v t).2) := by
      induction t with
      | zero => rfl
      | succ t ih => rw [run,ih,run]; rfl
    funext t
    exact congrArg Prod.snd (eq t)
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [List.map_append,List.map_singleton,snoc,snoc,ih,one]

variable (v : Trace X)

private theorem half (B : ℕ) :
    P.timed.feed (fun t => (pulse B t,v t)) none =
      fun t => (pulse (B*2) t,v t) := by
  have gate (t : ℕ) :
      P.timed.run none (fun t => (pulse B t,v t)) t =
        ((P.seed,decide (t/B%2 = 0)),(pulse (B*2) t,v t)) := by
    induction t with
    | zero => simp [run,timed,pulse]
    | succ t ih =>
      rw [run,ih]
      by_cases hit : B ∣ t+1
      · have next := Nat.succ_div_of_dvd hit
        have even : (t+1)%(B*2) = 0 ↔ ¬ t/B%2 = 0 := by
          rw [← Nat.dvd_iff_mod_eq_zero,← Nat.dvd_div_iff_mul_dvd hit,
            Nat.dvd_iff_mod_eq_zero,next]
          omega
        simp [timed,pulse,Nat.dvd_iff_mod_eq_zero.mp hit,next,even,
          show (t/B+1)%2 = 0 ↔ ¬ t/B%2 = 0 by omega]
        apply Bool.eq_iff_iff.mpr
        simp
      have miss : ¬B*2 ∣ t+1 := fun h => hit (dvd_trans (dvd_mul_right ..) h)
      simp [timed,pulse,← Nat.dvd_iff_mod_eq_zero,hit,miss,Nat.succ_div_of_not_dvd hit]
  funext t
  exact congrArg Prod.snd (gate t)

theorem divide (k : ℕ) :
    P.timed.scan (fun t => (true,v t)) (List.replicate k none) =
      fun t => (pulse (2^k) t,v t) := by
  induction k with
  | zero => funext t; simp [scan,pulse,Nat.mod_one]
  | succ k ih =>
    rw [List.replicate_add,List.replicate_one,snoc,ih,half,pow_succ]

end Pipe

namespace Station

open Column

variable {α β E : Type} (C : CellAutomaton (Option β) (Option E))
    (T : Table (Option α) (Option β))

private def plain (x : Word α) := x.map fun a => ((a,none) : Mark α)

private def idle (x : Word α) : Trace (Config (Data C T)) :=
  fun t p => ((T.compile C).nextt x t p,fun _ => none,fun _ => none)

private theorem stem (x : Word α) (z : Trace Bool) :
    (processor C T).pipe.scan (empty z) (plain x) =
      bus z (idle C T x) x.length := by
  have ok : (processor C T).Realizes z (idle C T x) (plain x) := by
    intro j inside
    have fit : j < x.length := by simpa [plain] using inside
    have atSite : (plain x)[j] = (x[j],none) := by simp [plain]
    have blank (pos : Bool) : new T (E := E) none pos = fun _ => none := rfl
    rw [atSite]
    constructor
    · have first := (Column.exact (T.compile C) x j fit).first
      simp only [ordinary,Prod.mk.injEq] at first
      simp [processor,idle,← first.1,← first.2,blank]
    intro t p _
    have file : copy C T (idle C T x t (p-1)) (idle C T x t p) (idle C T x t (p+1)) =
        fun _ => none := by
      funext i
      simp only [copy]
      generalize follow C _ _ = d
      cases d.1 with
      | none => rfl
      | some j =>
        obtain ⟨j,i⟩ := j
        fin_cases j <;> rfl
    simp only [processor,file]
    simp [idle,blank,CellAutomaton.next_apply]
  rw [scan ok,show (plain x).length = x.length by simp [plain]]

variable (x : Word α) (n G k : ℕ) (bit : Fin G → Bool)

private theorem prefix_eq :
    (marked x n G bit).take (n-G) = plain (x.take (n-G)) := by
  apply List.ext_getElem (by simp [plain])
  intro i hi _
  have early : i+G < n := by simp only [List.length_take] at hi; omega
  simp [marked,plain,ink,not_le_of_gt early]

def program :=
  (plain (x.take (n-G))).map some ++ List.replicate k none ++
    ((marked x n G bit).drop (n-G)).map some

theorem program_length : (program x n G k bit).length = x.length+k := by
  simp [program,plain]; omega

def bare (a : α) : Option (Mark α) := some (a,none)

theorem splice (w : Word α) (size : w.length+G = n) :
    program (w ++ x) n G k bit =
      w.map bare ++ List.replicate k none ++ (marked x G G bit).map some := by
  have tail : (marked (w ++ x) n G bit).drop w.length = marked x G G bit := by
    apply List.ext_getElem (by simp)
    intro j _ _
    have same : ink n G bit (w.length+j) = ink G G bit j := by
      simp only [ink]
      split <;> split
      · congr 2; apply Fin.ext; simp; omega
      · omega
      · omega
      · rfl
    simp [marked,List.getElem_append_right (show w.length ≤ w.length+j by omega),same]
  rw [program,show n-G = w.length by omega,List.take_left,tail]
  simp only [plain,List.map_map]
  rfl

theorem clocked :
    (processor C T).pipe.timed.scan (empty (fun _ => true)) (program x n G k bit) =
      (processor C T).pipe.scan (empty (pulse (2^k))) (marked x n G bit) := by
  have clock :
      (processor C T).pipe.timed.scan (empty (fun _ => true))
        ((plain (x.take (n-G))).map some ++ List.replicate k none) =
      (processor C T).pipe.scan (empty (pulse (2^k))) (plain (x.take (n-G))) := by
    rw [Pipe.append,Pipe.plain,stem,stem]
    exact Pipe.divide _ (fun t =>
      (bus (fun _ => true) (idle C T (x.take (n-G))) (x.take (n-G)).length t).2) k
  rw [program,Pipe.append,clock,Pipe.plain,← prefix_eq x n G bit,← Pipe.append,
    List.take_append_drop]

theorem epoch_power (l : ℕ) : epoch (2^l) = 2^(2+l+2^l) := by
  rw [epoch,pow_add,pow_add]; rfl

theorem output {I : Type} [DecidableEq I] (code : ℕ → Pipe.Op (Option (Mark α)) I)
    {ops : Word (Pipe.Op (Option (Mark α)) I)} (load : Pipe.Loaded code ops)
    (a : Pipe.Op (Option (Mark α)) I) (here : code ops.length = a)
    (track : I) (address : Pipe.tapes (ops ++ [a]) track = program x n G k bit)
    (b : ℕ) (live : (b+1)*2^k < x.length) (sign : Bool) (i : T.Slot) :
    let t := (b+1)*2^k
    let p := side x.length t sign
    let site := (processor C T).pipe.timed.line (empty (fun _ => true)) code
      (ops.length+t+1) ops.length
    (site.2.bind fun u => read C T sign i (u track).2.1) =
      (summary C T x (b*2^k) (stamp n G (b*2^k)) (2^k) p i).map
        (fun v => (project T G bit v.1,v.2)) := by
  dsimp only
  rw [Pipe.output _ _ _ load a here,Option.bind_some]
  simp only [address,clocked]
  exact completed C T x n G _ bit (by positivity) b live sign i

end Station
end CellularAutomata.UniformLocal.Pace.Packing
