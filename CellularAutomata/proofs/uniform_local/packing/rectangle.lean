import CellularAutomata.proofs.uniform_local.packing.observer

/-!
# A rectangular batch of addressed packets

Use twelve lanes on a slice ending at `stop`. Each lane contains
`2^k` packets of `L` letters. Put one bit of the within-group address
on each of the first `G` letters of a packet, on the *input* track.
Thus no separate clock or ordering of two event streams is needed.
-/

namespace CellularAutomata.UniformLocal.Pace.Packing

structure Rectangle where
  n : ℕ
  d : ℕ
  k : ℕ
  G : ℕ
  L : ℕ
  stop : ℕ

namespace Rectangle

structure Label (β : Type) where
  start : Bool
  quarter : Option (Fin 4)
  mark : Option Bool
  gate : Option (Gate (Option β))
  deriving DecidableEq, Fintype, Inhabited

variable {β : Type} (r : Rectangle)

def width := 2^r.k * r.L
def stem := r.n - (r.L+r.k)

structure Valid : Prop where
  suffix : r.d ≤ r.n
  tail : 32*(r.L+r.k+1) ≤ r.d
  left : r.n-r.d + 12*r.width ≤ r.stop
  right : r.stop ≤ r.stem
  live : 0 < r.L
  group : r.G ≤ r.k ∧ r.G ≤ r.L

def tag (q : ℕ) :=
  let bits := digits r.k (q%2^r.k)
  ((bits.drop (r.k-r.G))[q/2^r.k]?).getD false

def label (p : ℕ) : Label β :=
  ⟨decide (p = r.n-r.d),
   if p = r.n-r.d+r.d/4 then some ⟨r.d%4,by omega⟩ else none,
   if p < r.stop ∧ r.stop ≤ p+12*r.width then some (r.tag ((r.stop-1-p)/12)) else none,
   none⟩

def header : Word (Label β) := (List.range r.stem).map r.label

def key (g : Gate (Option β)) : Label β := ⟨false,none,none,some g⟩

def input (gs : Word (Gate (Option β))) := r.header ++ gs.map key

def ask (β : Type) : Request (Label β) where
  d := r.d
  k := r.k
  G := r.G
  stem := r.input (List.replicate r.L .pass)
  bit _ a := key (.bit a)

def raw (ds : Word Bool) : Word (Label β) :=
  r.input (List.replicate r.L .pass ++ ds.map Gate.bit)

def query (ds : Word Bool) (v : Word (Option β)) :=
  r.input (ds.map Gate.bit ++ v.map Gate.check)

def blank (β : Type) : Label β := ⟨false,none,none,none⟩

def trunk (β : Type) (H : ℕ) := List.replicate (2*H) (blank β)

def name (u : Word (Label β)) :=
  let a := u.findIdx Label.start
  let b := u.findIdx (fun x => x.quarter.isSome)
  a + 4*(b-a) + (((u[b]?).bind Label.quarter).getD 0).val

@[simp] theorem header_length : (r.header (β := β)).length = r.stem := by simp [header]

theorem address_eq (b : Fin r.k → Bool) :
    address (r.ask β).stem (r.ask β).bit b = r.raw (List.ofFn b) := by
  simp [ask,address,raw,input,List.map_ofFn,Function.comp_def]

variable {r} (valid : r.Valid)

include valid

theorem dimensions : r.stem+(r.L+r.k) = r.n ∧ 0 < r.stem ∧ 2^r.k ≤ r.d := by
  have le := valid.suffix
  have short := valid.tail
  have left := valid.left
  have right := valid.right
  have many := Nat.mul_le_mul_left (2^r.k) (show 1 ≤ r.L from valid.live)
  rw [Nat.mul_one] at many
  unfold stem width at *
  omega

theorem named {u v : Word (Label β)} (pre : u <+: r.header ++ v)
    (long : 2*r.n < 2*u.length+r.d) : name u = r.n := by
  have left := valid.suffix
  have short := valid.tail
  have len := (dimensions valid).1
  let a := r.n-r.d
  let b := a+r.d/4
  have inside : b < u.length ∧ b < r.stem := by unfold b a; omega
  have atIndex (i) (le : i ≤ b) : u[i]'(by omega) = r.label i := by
    rw [pre.getElem,List.getElem_append_left (by rw [header_length]; omega)]
    simp [header]
  have first : u.findIdx Label.start = a := by
    rw [List.findIdx_eq (show a < u.length by unfold b at *; omega)]
    constructor
    · rw [atIndex _ (by unfold b;omega)]; simp [label,a]
    intro j lt
    rw [atIndex _ (by unfold b;omega)]
    simp [label,show j ≠ r.n-r.d from lt.ne]
  have second : u.findIdx (fun x => x.quarter.isSome) = b := by
    rw [List.findIdx_eq inside.1]
    constructor
    · rw [atIndex _ le_rfl]; simp [label,b,a]
    intro j lt
    rw [atIndex _ lt.le]
    simp [label,show j ≠ r.n-r.d+r.d/4 from lt.ne]
  simp only [name,first,second,List.getElem?_eq_getElem inside.1,atIndex _ le_rfl,
    label,ite_eq_left (show b = r.n-r.d+r.d/4 from rfl),Option.bind_some,Option.getD_some]
  unfold b a
  omega

theorem plain_header (β : Type) :
    r.header.take (r.n-r.d) = List.replicate (r.n-r.d) (blank β) := by
  have left := valid.left
  have right := valid.right
  apply List.ext_getElem (by simp;omega)
  intro i _ hi
  have lt : i < r.n-r.d := by simpa using hi
  simp [header,label,blank,lt.ne,show i ≠ r.n-r.d+r.d/4 by omega,
    show ¬r.stop ≤ i+12*r.width by omega]

theorem fits [Alphabet β] {T : Reader (Label β) β} {D H : ℕ}
    (band : H ≤ r.n ∧ r.n ≤ 2*H) (large : threshold T D (2^r.G) ≤ r.d) :
    (r.ask β).Fits T D H (trunk β H) name r.n := by
  obtain ⟨eq,_,bits⟩ := dimensions valid
  have left := valid.left
  have right := valid.right
  refine ⟨band,⟨large,valid.suffix⟩,?_,⟨valid.group.1,bits⟩,?_,?_⟩
  · simp [ask,input,Nat.add_assoc,eq]
  · simp only [ask,input,List.take_append_of_le_length
      (by rw [header_length];omega : r.n-r.d ≤ (r.header (β := β)).length),plain_header valid]
    rw [trunk,List.prefix_replicate_iff,List.length_replicate]
    exact ⟨by omega,rfl⟩
  intro x mem u pre long
  obtain ⟨b,rfl⟩ := mem_variants.mp mem
  rw [address_eq] at pre
  exact named valid pre long

end Rectangle
end CellularAutomata.UniformLocal.Pace.Packing
