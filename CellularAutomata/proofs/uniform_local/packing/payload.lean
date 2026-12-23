import CellularAutomata.proofs.uniform_local.packing.rectangle

/-!
# The actual payload at a mesh sample

Align a carrier lane to a requested residue, not to the global end of
the input. The same header works when the pass columns are moved to
the end to make room for the checks.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing.Rectangle

variable {β : Type} [Alphabet β]

def matchesLetter (v : Option β) (x : Bool × β) :=
  v.elim true fun b => decide (x.2 = b)

def reader (i : Fin 12) : Observer (Label β × β) (Bool × β) (Option β) where
  lane := i
  mark x := x.1.mark.map (fun a => (a,x.2))
  control x := x.1.gate
  test := matchesLetter

variable (r : Rectangle) (z : Fin 12)

def startTime := (9*r.stem+z.val-r.stop+11)/12

def lane : Fin 12 :=
  ⟨12*r.startTime z - (9*r.stem+z.val-r.stop),by unfold startTime; omega⟩

def place (q : ℕ) := r.stop - (12*q+z.val+1)

def value (y : Word β) (q : ℕ) := (r.tag q,y[r.place z q]?.getD default)

def payload (y : Word β) (ds : Word Bool) :=
  (List.range r.L).map fun i => r.value z y (number ds+2^r.k*i)

def base (y : Word β) := (r.header (β := β)).zip (y.take r.stem)

variable {r} (valid : r.Valid) {y : Word β} (len : y.length = r.n)

theorem payload_length (y : Word β) (ds : Word Bool) :
    (r.payload z y ds).length = r.L := by simp [payload]

omit [Alphabet β] in
private theorem base_length (ok : r.Valid) (size : y.length = r.n) :
    (r.base y).length = r.stem := by
  have := (dimensions ok).1
  simp [base,size,min_eq_left (show r.stem ≤ r.n by omega)]

include valid len

private theorem cell {i : ℕ} (lt : i < r.stem) :
    (r.base y)[i]? = some (r.label i,y[i]?.getD default) := by
  have := (dimensions valid).1
  refine List.getElem?_zip_eq_some.mpr ⟨?_,?_⟩
  · simp [header,List.getElem?_range lt]
  rw [List.getElem?_take_of_lt lt,List.getElem?_eq_getElem (by omega : i < y.length)]
  rfl

private theorem at_header (i : Fin 12) : (r.base y).getLast?.bind (reader i).control = none := by
  have := (dimensions valid).2.1
  rw [List.getLast?_eq_getElem?,base_length valid len,cell valid len (by omega)]
  rfl

omit len [Alphabet β] in
theorem clock : 12*r.startTime z + r.stop = 9*r.stem + z.val + (r.lane z).val := by
  have := valid.right
  simp only [lane,startTime]
  omega

omit len [Alphabet β] in
theorem position {q : ℕ} (lt : q < r.width) :
    r.place z q + 12*q+z.val+1 = r.stop ∧ r.place z q < r.stem := by
  have := valid.left
  have := valid.right
  unfold place; omega

private theorem initial :
    Train (Gate.data ((reader (r.lane z)).flow (r.base y))) (r.startTime z) 1 r.width
      (r.value z y) := by
  have time := clock z valid
  have left := valid.left
  intro t x
  rw [Observer.source _ _ (at_header valid len _),base_length valid len]
  change (Post.read (r.base y) (Post.index r.stem t (r.lane z))).bind
    (reader (r.lane z)).mark = some x ↔ _
  rw [Post.read,Option.bind_eq_some_iff]
  simp only [Post.index,one_mul]
  constructor
  · rintro ⟨a,got,hx⟩
    split at got
    next pos =>
      let p := ((9*(r.stem:ℤ)-12*t+(r.lane z).val)-1).toNat
      have lt : p < r.stem := by
        have fit := (List.getElem?_eq_some_iff.mp got).choose
        rwa [base_length valid len] at fit
      have eq : a = (r.label p,y[p]?.getD default) := Option.some.inj
        (got.symm.trans (cell valid len lt))
      subst a
      change (r.label (β := β) p).mark.map (fun c => (c,y[p]?.getD default)) = some x at hx
      simp only [label] at hx
      split at hx
      next inside =>
        let q := (r.stop-1-p)/12
        have idx : p+1+12*t = 9*r.stem+(r.lane z).val := by unfold p; omega
        refine ⟨q,by unfold q; omega,by unfold q; omega,?_⟩
        rw [value,show r.place z q = p by unfold place q; omega]
        exact Option.some.inj hx
      contradiction
    contradiction
  rintro ⟨q,lt,rfl,rfl⟩
  obtain ⟨eq,bound⟩ := position z valid lt
  refine ⟨(r.label (r.place z q),y[r.place z q]?.getD default),?_,?_⟩
  · rw [ite_eq_left (by omega),show
      (9*(r.stem:ℤ)-12*(↑(r.startTime z+q):ℤ)+(r.lane z).val-1).toNat = r.place z q by omega]
    exact cell valid len bound
  simp only [reader,label,value,ite_eq_left (show r.place z q < r.stop ∧
    r.stop ≤ r.place z q+12*r.width by omega),
    show (r.stop-1-r.place z q)/12 = q by omega,Option.map_some]

theorem feed (gs : Word (Gate (Option β))) (size : gs.length = r.L+r.k) :
    (reader (r.lane z)).flow ((r.input gs).zip y) =
      Gate.chain matchesLetter ((reader (r.lane z)).flow (r.base y)) gs := by
  have total := (dimensions valid).1
  have join : (r.input gs).zip y = r.base y ++ (gs.map key).zip (y.drop r.stem) := by
    rw [base,← List.zip_append (by simp [len,min_eq_left (show r.stem ≤ r.n by omega)]),
      List.take_append_drop]
    rfl
  rw [join]
  apply Observer.append
  change ((gs.map key).zip (y.drop r.stem)).map (Label.gate ∘ Prod.fst) = gs.map some
  rw [← List.map_map,
    List.map_fst_zip (by simp;omega),List.map_map]
  rfl

omit len [Alphabet β] in
theorem window {ds : Word Bool} (bits : ds.length = r.k) :
    bottom r.n < r.startTime z+r.L+r.k+number ds ∧
    ∀ i < r.L, r.startTime z+r.L+r.k+number ds+2^r.k*i ≤ top r.n := by
  have time := clock z valid
  have left := valid.left
  have right := valid.right
  have short := valid.tail.trans valid.suffix
  have size := (dimensions valid).1
  have small := number_lt ds
  rw [bits] at small
  unfold width at left
  unfold bottom top
  refine ⟨by omega,fun i lt => ?_⟩
  have := Nat.mul_le_mul_left (2^r.k) (show i+1 ≤ r.L from lt)
  rw [Nat.mul_succ] at this
  omega

theorem observe {span : ℕ} (wide : span ≤ 2^r.k) {ds : Word Bool} (bits : ds.length = r.k) :
    let C := (reader (β := β) (r.lane z)).ca
    let w := (r.raw (β := β) ds).zip y
    Suitable C w span r.L ∧ packet C w = r.payload z y ds := by
  have lenW : ((r.raw (β := β) ds).zip y).length = r.n := by
    simp [raw,input,len,bits,(dimensions valid).1]
  have live := Gate.skip matchesLetter r.L (initial z valid len)
  have stream := Gate.select_all matchesLetter ds (by decide : 0 < 1)
    (l := r.L) (by rw [bits]; exact live)
  rw [bits,one_mul,one_mul] at stream
  obtain ⟨lo,hi⟩ := window z valid bits
  apply Train.suitable (b := r.startTime z+r.L+r.k+number ds) (s := 2^r.k)
    (f := fun i => r.value z y (number ds+2^r.k*i)) _ (by positivity) wide
    (by rwa [lenW]) (by rwa [lenW])
  rw [Observer.data,raw,feed z valid len _ (by simp [bits]),Gate.chain_append]
  exact stream

theorem comparison {ds : Word Bool} (bits : ds.length = r.k)
    {v : Word (Option β)} (size : v.length = r.L) :
    (r.query ds v).zip y ∈ (reader (r.lane z)).checker.L ↔
      ∀ i hi, matchesLetter v[i] (r.value z y (number ds+2^r.k*i)) = true := by
  have total := (dimensions valid).1
  have lenW : ((r.query ds v).zip y).length = r.n := by
    simp [query,input,len,bits,size,Nat.add_comm r.k r.L,total]
  have ne : (r.query ds v).zip y ≠ [] := by
    have := valid.live
    exact List.ne_nil_of_length_pos (by omega)
  rw [Observer.accepts _ _ ne,lenW,query,feed z valid len _ (by simp [bits,size,Nat.add_comm]),
    Gate.chain_append]
  have stream := Gate.select_all matchesLetter ds (by decide : 0 < 1)
    (l := r.L) (by rw [bits]; exact initial z valid len)
  rw [bits,one_mul,one_mul,← size] at stream
  have live := valid.live
  apply Gate.verify _ _ (List.ne_nil_of_length_pos (by omega)) (by positivity) stream
  intro i hi
  have := (window z valid bits).2 i (by omega)
  unfold top at this
  omega

end CellularAutomata.UniformLocal.Pace.Packing.Rectangle
