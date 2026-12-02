import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130259__k12

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simp [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq

theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace Transfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Sum.inl b ∈ ins) : ∃ c, (simplify op m ins).2 = Sum.inl c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Sum.inl false) = Sum.inl c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Sum.inl false) = Sum.inl (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Sum.inl false) = Sum.inl c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Sum.inl false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Sum.inl false) ≠ Sum.inl c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Sum.inl false) = Sum.inl b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Sum.inl false)
      = Sum.inl b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      statVal (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y))
        ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) with
  | inl c => exact absurd hst (hout b c)
  | inr j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end Transfer

namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def A:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def B:=0xffffffff00000000ffffffff00000000
def I:=0xcccccccccccccccccccccccccccccccc
def J:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def M:=0xff00ff00ff00ff00ff00ff00ff00ff00
def N:=0xffff0000ffff0000ffff0000ffff0000
def O:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def X:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def Y:=0xffccffccffccffccffccffccffccffcc
def ab:=0x33003300330033003300330033003300
def ac:=0xcc00cc00cc00cc00cc00cc00cc00cc
def ad:=0xffff000000000000ffff00000000
def ae:=0x33cc33cc33cc33cc33cc33cc33cc33cc
def af:=0xffffcc00ffffcc00ffffcc00ffffcc00
def ag:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def ah:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def ai:=0x30303030303030303030303030303030
def ak:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def al:=0xffccffcc00000000ffccffcc00000000
def an:=0xffccffcc00000000ffccffcc
def ao:=0xff00ff0000000000ff00ff00000000
def ap:=0x33333333000000003333333300000000
def aq:=0xffffffffccccccccffffffffcccccccc
def as:=0xffffffffff00ff00ffffffffff00ff00
def au:=0xaaaaaaaa00000000aaaaaaaa
def aw:=0xffff0000cccc0000ffff0000cccc
def ay:=0xffff0000ff000000ffff0000ff00
def az:=0xaaaaaaaa00000000aaaaaaaa00000000
def aA:=0xaaaaaaaa88888888aaaaaaaa88888888
def aB:=0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00
def aC:=0xffff0000ffffaaaaffff0000ffffaaaa
def aD:=0x22222222222222222222222222222222
def aE:=0xaaaaaaaa88008800aaaaaaaa88008800
def aF:=0xffffffffcc00cc00ffffffffcc00cc00
def aG:=0xfafafafaf0f0f0f0fafafafaf0f0f0f0
def aH:=0xcccccccc00000000cccccccc
def aI:=0xff00ff0000000000ff00ff00
def aJ:=0x330033000000000033003300000000
def aK:=0x88888888888888888888888888888888
def aL:=0xaaaaaaaaaa88aa88aaaaaaaaaa88aa88
def aM:=0xcccccccc00000000cccccccc00000000
def aN:=0xff00ff0000000000ff00ff0000000000
def aO:=0xffffcc0000000000ffffcc0000000000
def aP:=0xffffffffffccffccffffffffffccffcc
def aQ:=0xf0c0f0c000000000f0c0f0c
def aR:=0xffff0000ffcc0000ffff0000ffcc
def aS:=0x220022002200220022002200220022
def aT:=0xaa00aa00aa00aa00aa00aa00aa00aa
def aU:=0xff00ff00cc00cc00ff00ff00cc00cc
def aV:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def aW:=0xf0c0f0c000000000f0c0f0c00000000
def aX:=0x33333333330033003333333333003300
def aY:=0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def aZ:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def a0:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def ba:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def bc:=0xbabababababababababababababababa
def bd:=0xccffccffccccccccccffccffcccccccc
def be:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def bf:=0xfafafafafafafafafafafafafafafafa
def bg:=0xff33ff33ff00ff00ff33ff33ff00ff00
def bh:=0xffff0000ffffccccffff0000ffffcccc
def bi:=0xffff0000ffffff00ffff0000ffffff00
def bk:=0xffff0000ffffffccffff0000ffffffcc
def bn:=0x33ff00000000000033ff00000000
def bo:=0xffff0000cc000000ffff0000cc00
def bp:=0x33ff33ff0000000033ff33ff00000000
def bq:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def bt:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def bu:=0xcc00cc00cccccccccc00cc00cccccccc
def bv:=0xcc00cc00ff00ff00cc00cc00ff00ff00
def bw:=0xcc00ffffcc00cc00cc00ffffcc00cc00
def bx:=0xcccccccccc00cc00cccccccccc00cc00
def bz:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def bA:=0xeeeeeeeecccccccceeeeeeeecccccccc
def bB:=0xf300f300f300f300f300f300f300f300
def bC:=0xff00ff00cc00cc00ff00ff00cc00cc00
def bD:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def bE:=0xff30ff30ff30ff30ff30ff30ff30ff30
def bF:=0xffaaffaaff00ff00ffaaffaaff00ff00
def bG:=0xffff00000f0c0000ffff00000f0c
def bH:=0x30c030c030c030c030c030c030c030c
def bI:=0x50405040f0c0f0c050405040f0c0f0c
def bJ:=0xa080a080a080a080a080a080a080a08
def bK:=0xf0e0f0e0f0c0f0c0f0e0f0e0f0c0f0c
def bL:=0xf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c
def bM:=0x33ff33ff33cc33cc33ff33ff33cc33cc
def bN:=0x44444444cccccccc44444444cccccccc
def bO:=0x50505050505050505050505050505050
def bP:=0x55005500ff00ff0055005500ff00ff00
def bQ:=0x55445544ffccffcc55445544ffccffcc
def bR:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def bS:=0xa0a2a0a2a0a2a0a2a0a2a0a2a0a2a0a2
def bT:=0xa0a2a0a2aaaaaaaaa0a2a0a2aaaaaaaa
def bU:=0xa8a2a8a2a8a2a8a2a8a2a8a2a8a2a8a2
def bV:=0xaaaaaaaa0a080a08aaaaaaaa0a080a08
def bW:=0xafaeafae0f0c0f0cafaeafae0f0c0f0c
def bX:=0xf0f2f0f2f0f2f0f2f0f2f0f2f0f2f0f2
def bY:=0xf0f3f0f300000000f0f3f0f300000000
def bZ:=0xf0f3f0f3f0f0f0f0f0f3f0f3f0f0f0f0
def b0:=0xffeeffeeffccffccffeeffeeffccffcc
def cc:=0xffff0000ffff0f0cffff0000ffff0f0c
def cd:=0xffffffff0f0c0f0cffffffff0f0c0f0c
def ce:=0xffff000000cc0000ffff000000cc
def cf:=0xffff000033000000ffff00003300
def cg:=0xc000c000c000c000c000c000c000c
def ch:=0x330033ffccffcc00330033ffccffcc
def ci:=0xcc00cccccccccc00cc00cccccccccc
def cj:=0xcc00ccffccffcc00cc00ccffccffcc
def ck:=0xee00ee00cc00cc00ee00ee00cc00cc
def cl:=0xff00ff000c000c00ff00ff000c000c
def cm:=0xff00ffff00ff0000ff00ffff00ff00
def co:=0x3000300030003000300030003000300
def cp:=0xd0c0d0c0f0c0f0c0d0c0d0c0f0c0f0c
def cq:=0xf040f040f0c0f0c0f040f040f0c0f0c
def cr:=0x33003300ff00ff0033003300ff00ff00
def ct:=0x33003300ffccffcc33003300ffccffcc
def cu:=0x33223322330033003322332233003300
def cv:=0x33333333030003003333333303000300
def cw:=0x33333333cccccccc33333333cccccccc
def cA:=0x33ff33ff00cc00cc33ff33ff00cc00cc
def cB:=0x33ff33ff030c030c33ff33ff030c030c
def cC:=0x33ff33ff3300330033ff33ff33003300
def cD:=0x44444444444444444444444444444444
def cE:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def cF:=0x55005500550055005500550055005500
def cG:=0x77007700770077007700770077007700
def cH:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def cI:=0xa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aa
def cJ:=0xaaa2aaa2aaa2aaa2aaa2aaa2aaa2aaa2
def cK:=0xaaeeaaee00cc00ccaaeeaaee00cc00cc
def cL:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def cM:=0xbbaabbaa33003300bbaabbaa33003300
def cN:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def cO:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def cP:=0xcc22cc22cc22cc22cc22cc22cc22cc22
def cQ:=0xcc33cc33cc00cc00cc33cc33cc00cc00
def cR:=0xcc44cc44cc44cc44cc44cc44cc44cc44
def cS:=0xcccccccc00cc00cccccccccc00cc00cc
def cT:=0xccccccccffccffccccccccccffccffcc
def cU:=0xcceecceecceecceecceecceecceeccee
def cV:=0xccffccff00000000ccffccff00000000
def cW:=0xccffccffcc00cc00ccffccffcc00cc00
def cX:=0xcececececececececececececececece
def cY:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def cZ:=0xdd00dd00dd00dd00dd00dd00dd00dd00
def c2:=0xddccddccddccddccddccddccddccddcc
def c3:=0xddccddccffccffccddccddccffccffcc
def c4:=0xeeaaeeaacc00cc00eeaaeeaacc00cc00
def c5:=0xeecceecceecceecceecceecceecceecc
def c6:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def c7:=0xff00ff0033003300ff00ff0033003300
def c8:=0xff00ff00ffccffccff00ff00ffccffcc
def c9:=0xff22ff22ff22ff22ff22ff22ff22ff22
def da:=0xff33ff3300000000ff33ff3300000000
def db:=0xff33ff33cc00cc00ff33ff33cc00cc00
def dc:=0xff44ff44ffccffccff44ff44ffccffcc
def dd:=0xff88ff88ff88ff88ff88ff88ff88ff88
def de:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def df:=0xffccffcc00cc00ccffccffcc00cc00cc
def dg:=0xffccffcc33003300ffccffcc33003300
def dh:=0xffccffccccccccccffccffcccccccccc
def di:=0xffccffccff00ff00ffccffccff00ff00
def dj:=0xffffffff00cc00ccffffffff00cc00cc
def dk:=0xffffffff33003300ffffffff33003300
def s1_T : Nat := 0x7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,7,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (2,0)) (RL (3,7))) (RN (RL (5,7)) (RL (6,7)))) (RN (RN (RL (4,0)) (RL (4,7))) (RL (2,7)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0 : List StP :=[([cL,I],[1,3]),([cH,J],[2,4])]
noncomputable def s1_D1 : BTree StP :=(BL s1_G1x0)
set_option maxHeartbeats 0 in
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0 : List StP :=[([aK,I,J],[3,2,5]),([cD,I,J],[1,4,2,5,0]),([bR,I,J],[1,3,4]),([bO,I,J],[6,1,2,3,0])]
noncomputable def s1_D2 : BTree StP :=(BL s1_G2x0)
set_option maxHeartbeats 0 in
theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0 : List StP :=[([A,I,J],[1,3,7,2,5,0])]
noncomputable def s1_D3 : BTree StP :=(BL s1_G3x0)
set_option maxHeartbeats 0 in
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,5,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (3,7)) (RL (5,7))) (RL (1,0))) (RN (RL (4,0)) (RL (2,0)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0 : List StP :=[([I,c6],[3,1]),([cX,J],[2,1])]
noncomputable def s2_D1 : BTree StP :=(BL s2_G1x0)
set_option maxHeartbeats 0 in
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0 : List StP :=[([I,be,J],[4,2,1]),([aD,I,J],[5,2,3,1,0]),([I,J,bf],[4,5,2]),([aV,I,J],[4,3,1,5,0])]
noncomputable def s2_D2 : BTree StP :=(BL s2_G2x0)
set_option maxHeartbeats 0 in
theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0 : List StP :=[([A,I,J],[4,3,5,2,1,0])]
noncomputable def s2_D3 : BTree StP :=(BL s2_G3x0)
set_option maxHeartbeats 0 in
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,7,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (2,0)) (RL (5,7))) (RN (RL (1,7)) (RL (3,7)))) (RN (RN (RL (1,0)) (RL (2,7))) (RL (6,7)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D0 : BTree StP := BL []
theorem s3_I0 : LevelNT true s3_T 0 s3_D0 := levelEmpty
noncomputable def s3_G1x0 : List StP :=[([A,cO],[1,3]),([aZ,I],[1,3])]
noncomputable def s3_D1 : BTree StP :=(BL s3_G1x0)
set_option maxHeartbeats 0 in
theorem s3_C1x0 : K true s3_T s3_t 0 s3_D0 s3_G1x0 = true := rfl
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := (LL s3_B s3_W s3_I0 s3_C1x0)
noncomputable def s3_G2x0 : List StP :=[([bR,A,I],[4,1,5]),([aV,A,I],[2,3,1,5,0]),([A,ak,I],[2,4,3]),([ah,A,I],[6,2,1,4,0])]
noncomputable def s3_D2 : BTree StP :=(BL s3_G2x0)
set_option maxHeartbeats 0 in
theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
noncomputable def s3_G3x0 : List StP :=[([A,I,J],[1,2,5,4,7,0])]
noncomputable def s3_D3 : BTree StP :=(BL s3_G3x0)
set_option maxHeartbeats 0 in
theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 63 (rfl)
def s4_T : Nat := 0x76767676767676767676767676767676
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,5,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (2,0)) (RL (4,0))) (RL (1,0))) (RN (RL (5,7)) (RL (6,7)))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D0 : BTree StP := BL []
theorem s4_I0 : LevelNT true s4_T 0 s4_D0 := levelEmpty
noncomputable def s4_G1x0 : List StP :=[([A,cY],[1,2]),([bc,I],[1,2])]
noncomputable def s4_D1 : BTree StP :=(BL s4_G1x0)
set_option maxHeartbeats 0 in
theorem s4_C1x0 : K true s4_T s4_t 0 s4_D0 s4_G1x0 = true := rfl
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := (LL s4_B s4_W s4_I0 s4_C1x0)
noncomputable def s4_G2x0 : List StP :=[([A,I,bf],[1,2,3]),([bO,A,I],[4,1,5,2,0]),([A,I,ag],[3,4,1]),([ai,A,I],[3,5,2,4,0])]
noncomputable def s4_D2 : BTree StP :=(BL s4_G2x0)
set_option maxHeartbeats 0 in
theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0 : List StP :=[([A,I,J],[1,3,2,4,5,0])]
noncomputable def s4_D3 : BTree StP :=(BL s4_G3x0)
set_option maxHeartbeats 0 in
theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
theorem s4_L : LowN true s4_R s4_T 4 := lowSearchT s4_B s4_I3 63 (rfl)
def s5_T : Nat := 0x3e7c3e7c3e7c3e7c3e7c3e7c3e7c3e7c
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,1,9)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0x55555555555555555555555555555555,4,[1,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s5_B s1_B s1_L rfl,mkSlice (w:=8) s5_B s2_B s2_L rfl,mkSlice (w:=0) s5_B s3_B s3_L rfl,mkSlice (w:=1) s5_B s4_B s4_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s5_t : Tabs := (4,35,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RN (RN (RL (9,1)) (RL (3,1))) (RL (5,0))) (RN (RL (2,7)) (RL (11,7)))) (RN (RN (RL (4,0)) (RL (12,14))) (RN (RL (11,14)) (RL (4,14))))) (RN (RN (RN (RN (RL (6,0)) (RL (5,1))) (RL (10,14))) (RN (RL (2,1)) (RL (11,15)))) (RN (RN (RL (9,8)) (RL (6,8))) (RN (RL (4,1)) (RL (13,15)))))) (RN (RN (RN (RN (RN (RL (6,14)) (RL (12,0))) (RL (2,14))) (RN (RL (5,7)) (RL (10,8)))) (RN (RN (RL (6,7)) (RL (6,1))) (RN (RL (13,14)) (RL (4,8))))) (RN (RN (RN (RL (2,0)) (RL (2,8))) (RN (RL (3,0)) (RL (12,8)))) (RN (RN (RL (3,7)) (RL (10,0))) (RN (RL (4,7)) (RL (13,7))))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D2 : BTree StP := BL []
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := levelEmpty
noncomputable def s5_G3x0 : List StP :=[([aY,A,J,M],[11,12,8,5,20,24,22,6,7,23,1,3]),([aY,A,ag,M],[9,13,4,18,25,22,6,7,23,1,3]),([bc,I,J,bE],[11,12,13,9,2,1,4,31]),([bq,I,bz,J],[11,12,2,1,15,9,5,8])]
noncomputable def s5_G3x1 : List StP :=[([A,ak,ag,M],[14,16,11,12,2,1,3]),([aY,A,I,M],[9,17,10,4,18,25,22,6,7,23,1,3]),([bt,I,J,bD],[14,20,18,17,2,1,5,27]),([aZ,I,J,bB],[11,16,15,9,2,1,5,10,4])]
noncomputable def s5_G3x2 : List StP :=[([aY,A,ak,M],[11,12,8,20,24,22,6,7,23,1,3]),([bt,I,J,bB],[14,4,15,17,2,1,5,9]),([aZ,I,J,bD],[14,16,15,17,2,1,5,18]),([bc,I,bz,J],[11,12,2,1,13,9,15,8]),([bq,I,J,bE],[11,12,13,9,2,1,30,8])]
noncomputable def s5_D3 : BTree StP :=(BN (BL s5_G3x0) (BN (BL s5_G3x1) (BL s5_G3x2)))
set_option maxHeartbeats 0 in
theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
set_option maxHeartbeats 0 in
theorem s5_C3x1 : K true s5_T s5_t 2 s5_D2 s5_G3x1 = true := rfl
set_option maxHeartbeats 0 in
theorem s5_C3x2 : K true s5_T s5_t 2 s5_D2 s5_G3x2 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LN (LL s5_B s5_W s5_I2 s5_C3x0) (LN (LL s5_B s5_W s5_I2 s5_C3x1) (LL s5_B s5_W s5_I2 s5_C3x2)))
noncomputable def s5_G4x0 : List StP :=[([ai,A,I,J,M],[7,10,5,2,6,4,8,3,1,39,38,37,36]),([A,ak,J,ag,M],[14,16,7,6,8,32,29,5,1,2,0]),([A,I,J,ag,M],[14,16,13,9,7,6,10,8,4,21,5,19,1,2,0]),([ah,ai,A,J,M],[11,12,8,20,24,16,14,5,29,32,22,6,7,23,1,3,0]),([ai,bc,I,J,M],[16,15,2,11,12,13,9,1,4,8,3,38,0]),([ai,A,I,bz,J],[7,10,5,6,20,24,4,8,3,19,37,0])]
noncomputable def s5_G4x1 : List StP :=[([A,ak,ag,M],[19,7,8,6,4,33,2,1,3,26,0]),([ah,A,I,ag,M],[9,13,18,25,14,16,15,17,2,1,3,36,0]),([ai,A,J,ag,M],[16,14,29,32,13,9,11,12,2,1,3,36,0]),([ah,A,I,J,bD],[7,20,18,6,5,10,3,21,28,36,0]),([ah,ai,A,I,M],[9,13,4,18,25,15,17,10,30,34,22,6,7,23,1,3,0])]
noncomputable def s5_G4x2 : List StP :=[([ah,A,ak,J,M],[11,12,20,24,14,16,15,17,2,1,3,36,0]),([A,ak,I,ag,M],[13,9,7,6,10,25,18,4,1,2,0]),([ah,bt,I,J,M],[11,9,2,14,16,15,17,1,5,10,3,38,0]),([ai,A,I,J,bE],[7,29,30,6,4,8,3,26,19,36,0])]
noncomputable def s5_G4x3 : List StP :=[([ah,A,I,J,M],[7,4,27,2,6,5,10,3,1,39,38,37,36]),([ai,A,ak,I,M],[15,17,30,34,13,9,11,12,2,1,3,36,0]),([ah,aZ,I,J,M],[4,19,2,14,16,15,17,1,5,10,3,39,0]),([A,ak,I,J,M],[7,6,10,8,1,2,5,4,0]),([ah,A,I,J,bB],[7,4,8,6,5,10,3,21,28,37,0]),([ai,bq,I,J,M],[21,5,2,11,12,13,9,1,4,8,3,39,0])]
noncomputable def s5_D4 : BTree StP :=(BN (BL s5_G4x0) (BN (BN (BL s5_G4x1) (BL s5_G4x2)) (BL s5_G4x3)))
set_option maxHeartbeats 0 in
theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
set_option maxHeartbeats 0 in
theorem s5_C4x1 : K true s5_T s5_t 3 s5_D3 s5_G4x1 = true := rfl
set_option maxHeartbeats 0 in
theorem s5_C4x2 : K true s5_T s5_t 3 s5_D3 s5_G4x2 = true := rfl
set_option maxHeartbeats 0 in
theorem s5_C4x3 : K true s5_T s5_t 3 s5_D3 s5_G4x3 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LN (LL s5_B s5_W s5_I3 s5_C4x0) (LN (LN (LL s5_B s5_W s5_I3 s5_C4x1) (LL s5_B s5_W s5_I3 s5_C4x2)) (LL s5_B s5_W s5_I3 s5_C4x3)))
noncomputable def s5_G5x0 : List StP :=[([A,ak,I,J,M],[7,6,4,33,5,35,2,1,31,27,26,28,38,39,36,37,0]),([A,I,J,ag,M],[21,7,10,6,19,8,2,1,4,5,38,39,36,37,0]),([ah,A,I,J,M],[7,4,8,2,21,10,6,5,35,1,3,28,38,39,36,37,0]),([ai,A,I,J,M],[7,10,5,2,4,33,6,19,8,1,3,26,38,39,36,37,0])]
noncomputable def s5_D5 : BTree StP :=(BL s5_G5x0)
set_option maxHeartbeats 0 in
theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LL s5_B s5_W s5_I4 s5_C5x0)
noncomputable def s5_G6x0 : List StP :=[([A,I,J,M],[4,7,31,6,5,27,2,1,38,39,36,37,0])]
noncomputable def s5_D6 : BTree StP :=(BL s5_G6x0)
set_option maxHeartbeats 0 in
theorem s5_C6x0 : K true s5_T s5_t 5 s5_D5 s5_G6x0 = true := rfl
theorem s5_I6 : LevelNT true s5_T 6 s5_D6 := (LL s5_B s5_W s5_I5 s5_C6x0)
theorem s5_L : LowN true s5_R s5_T 7 := lowSearchT s5_B s5_I6 5 (rfl)
def s6_T : Nat := 0x6060606060606060606060606060606
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,6,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (1,3)) (RL (1,0))) (RL (2,0))) (RN (RN (RL (1,5)) (RL (2,3))) (RL (2,6)))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D0 : BTree StP := BL []
theorem s6_I0 : LevelNT true s6_T 0 s6_D0 := levelEmpty
noncomputable def s6_G1x0 : List StP :=[([bf,ag],[3,1]),([aV,ah],[3,1])]
noncomputable def s6_D1 : BTree StP :=(BL s6_G1x0)
set_option maxHeartbeats 0 in
theorem s6_C1x0 : K true s6_T s6_t 0 s6_D0 s6_G1x0 = true := rfl
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := (LL s6_B s6_W s6_I0 s6_C1x0)
noncomputable def s6_G2x0 : List StP :=[([I,J,bf],[2,3,1,4,0]),([aV,I,J],[3,1,2,4,0]),([A,J,ag],[4,5,6,2,0]),([ah,A,J],[5,6,4,2,0])]
noncomputable def s6_D2 : BTree StP :=(BL s6_G2x0)
set_option maxHeartbeats 0 in
theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
noncomputable def s6_G3x0 : List StP :=[([A,I,J],[3,5,1,6,4,2,0])]
noncomputable def s6_D3 : BTree StP :=(BL s6_G3x0)
set_option maxHeartbeats 0 in
theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearchT s6_B s6_I3 63 (rfl)
def s7_T : Nat := 0x3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  intro s hs; cases hs
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,6,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RL (1,2)) (RL (4,2))) (RL (3,0))) (RN (RN (RL (1,7)) (RL (5,0))) (RL (3,6)))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D1 : BTree StP := BL []
theorem s7_I1 : LevelNT true s7_T 1 s7_D1 := levelEmpty
noncomputable def s7_G2x0 : List StP :=[([A,I,J],[1,3,4,6,5,2])]
noncomputable def s7_D2 : BTree StP :=(BL s7_G2x0)
set_option maxHeartbeats 0 in
theorem s7_C2x0 : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := rfl
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_C2x0)
theorem s7_L : LowN true s7_R s7_T 3 := lowSearchT s7_B s7_I2 63 (rfl)
def s8_T : Nat := 0x7660766076607660766076607660766
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3]),(0x33333333333333333333333333333333,3,[0,2,3]),(0x55555555555555555555555555555555,3,[1,2,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s8_B s4_B s4_L rfl,mkSlice (w:=4) s8_B s6_B s6_L rfl,mkSlice (w:=0) s8_B s7_B s7_L rfl,mkSlice (w:=0) s8_B s7_B s7_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (1,[])) (RL (0,[(3,1,2)]))) (RL (0,[(1,1,2)]))) (RN (RL (3,[])) (RL (0,[(3,0,2)])))) (RN (RN (RN (RL (2,[])) (RL (0,[]))) (RL (0,[(3,0,2),(1,1,3)]))) (RN (RL (0,[(1,0,2)])) (RL (0,[(3,1,2),(1,0,3)])))))
def s8_t : Tabs := (10,26,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RN (RL (9,11)) (RL (8,0))) (RN (RL (9,13)) (RL (8,3)))) (RN (RN (RL (2,0)) (RL (2,3))) (RL (6,7)))) (RN (RN (RN (RL (1,0)) (RL (10,12))) (RL (10,14))) (RN (RN (RL (5,7)) (RL (8,13))) (RL (2,7))))) (RN (RN (RN (RN (RL (5,13)) (RL (1,11))) (RN (RL (1,3)) (RL (9,12)))) (RN (RN (RL (8,12)) (RL (6,12))) (RL (1,4)))) (RN (RN (RN (RL (10,11)) (RL (10,3))) (RL (2,11))) (RN (RN (RL (6,14)) (RL (8,14))) (RL (5,12)))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0 : List StP :=[([A,c2,J,M],[5,7,14,15,25,12,1,6,2,32]),([cN,I,J,M],[5,7,14,15,20,12,1,6,16,34])]
noncomputable def s8_D3 : BTree StP :=(BL s8_G3x0)
set_option maxHeartbeats 0 in
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
noncomputable def s8_G4x0 : List StP :=[([A,I,be,J,M],[21,10,3,13,4,5,7,1,6,9,17,2,28]),([A,I,J,M,de],[5,7,26,23,16,4,2,3,1,6,8,30,27]),([cF,A,I,J,M],[4,5,9,11,8,1,3,2,12,28,33,0]),([A,I,J,M,Y],[3,13,4,19,24,22,1,8,10,6,2,31,27]),([ab,A,I,J,M],[3,1,11,9,2,4,10,8,18,29,35,0])]
noncomputable def s8_D4 : BTree StP :=(BL s8_G4x0)
set_option maxHeartbeats 0 in
theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_C4x0)
noncomputable def s8_G5x0 : List StP :=[([A,I,J,M],[5,3,7,13,6,9,17,2,4,11,8,1,28,29,36,27,0])]
noncomputable def s8_D5 : BTree StP :=(BL s8_G5x0)
set_option maxHeartbeats 0 in
theorem s8_C5x0 : K true s8_T s8_t 4 s8_D4 s8_G5x0 = true := rfl
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := (LL s8_B s8_W s8_I4 s8_C5x0)
theorem s8_L : LowN true s8_R s8_T 6 := lowSearchT s8_B s8_I5 5 (rfl)
def s9_T : Nat := 0x5f1212005f1212005f1212005f1212
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,16,24),(4,0,16)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,2,3,4])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s8_B s8_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,14,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RL (1,0)) (RL (22,23))) (RN (RL (19,23)) (RL (9,13)))) (RN (RN (RL (16,0)) (RL (4,6))) (RL (19,3)))) (RN (RN (RN (RL (12,28)) (RL (4,0))) (RN (RL (19,27)) (RL (9,8)))) (RN (RN (RL (16,24)) (RL (9,11))) (RL (20,28))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D5 : BTree StP := BL []
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := levelEmpty
noncomputable def s9_G6x0 : List StP :=[([A,I,J,M,N],[11,1,12,9,10,5,4,6,14,3,7,8,13,2,15])]
noncomputable def s9_D6 : BTree StP :=(BL s9_G6x0)
set_option maxHeartbeats 0 in
theorem s9_C6x0 : K true s9_T s9_t 5 s9_D5 s9_G6x0 = true := rfl
theorem s9_I6 : LevelNT true s9_T 6 s9_D6 := (LL s9_B s9_W s9_I5 s9_C6x0)
theorem s9_L : LowN true s9_R s9_T 7 := lowSearchT s9_B s9_I6 48 (rfl)
def s10_T : Nat := 0x23ae23ae23ae23ae23ae23ae23ae23ae
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s2_B s2_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s10_t : Tabs := (1,9,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RL (1,0)) (RL (8,12))) (RL (2,6))) (RN (RL (13,15)) (RL (7,6)))) (RN (RN (RL (13,12)) (RL (7,15))) (RN (RL (2,0)) (RL (8,0))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D3 : BTree StP := BL []
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := levelEmpty
noncomputable def s10_G4x0 : List StP :=[([A,I,J,M],[4,1,3,7,9,8,6,2,5,10])]
noncomputable def s10_D4 : BTree StP :=(BL s10_G4x0)
set_option maxHeartbeats 0 in
theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_C4x0)
theorem s10_L : LowN true s10_R s10_T 5 := lowSearchT s10_B s10_I4 5 (rfl)
def s11_T : Nat := 0x23ae000023ae000023ae000023ae
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,1,17)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s11_B s10_B s10_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[(1,0,2)])) (RL (0,[(3,0,2)])))
def s11_t : Tabs := (2,11,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RL (1,0)) (RL (8,0))) (RL (2,6))) (RN (RN (RL (13,15)) (RL (8,24))) (RL (7,23)))) (RN (RN (RN (RL (13,12)) (RL (8,12))) (RL (7,15))) (RN (RL (2,0)) (RL (7,6))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D4 : BTree StP := BL []
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := levelEmpty
noncomputable def s11_G5x0 : List StP :=[([A,I,J,M,N],[4,1,3,8,10,9,6,2,11,7,5,12,13])]
noncomputable def s11_D5 : BTree StP :=(BL s11_G5x0)
set_option maxHeartbeats 0 in
theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_C5x0)
theorem s11_L : LowN true s11_R s11_T 6 := lowSearchT s11_B s11_I5 48 (rfl)
def s12_T : Nat := 0x70c070c070c070c070c070c070c070c
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,2,6),(3,0,8)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s12_B s1_B s1_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[(0,0,1)])) (RL (0,[(3,0,1)]))) (RN (RL (0,[(0,0,2)])) (RL (0,[(3,0,2)]))))
def s12_t : Tabs := (4,7,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RL (10,11)) (RL (8,0))) (RN (RL (3,11)) (RL (9,11)))) (RN (RN (RL (2,0)) (RL (8,12))) (RL (3,7)))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D3 : BTree StP := BL []
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := levelEmpty
noncomputable def s12_G4x0 : List StP :=[([A,I,J,M],[2,7,1,6,4,5,3,8,10,9,11])]
noncomputable def s12_D4 : BTree StP :=(BL s12_G4x0)
set_option maxHeartbeats 0 in
theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_C4x0)
theorem s12_L : LowN true s12_R s12_T 5 := lowSearchT s12_B s12_I4 5 (rfl)
def s13_T : Nat := 0x70c0000070c0000070c0000070c
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,2,6),(3,0,8),(4,2,18)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,5,[0,1,2,3])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s13_B s12_B s12_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[(0,0,1)])) (RL (0,[(3,0,3)]))) (RL (0,[(1,2,3)]))) (RN (RN (RL (0,[(1,0,2)])) (RL (0,[]))) (RL (0,[(2,1,2)])))) (RN (RN (RN (RL (0,[(0,0,3)])) (RL (0,[(3,2,3)]))) (RL (0,[(2,0,2)]))) (RN (RL (0,[(1,1,2)])) (RL (0,[(3,0,1)])))))
def s13_t : Tabs := (11,9,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RL (10,11)) (RL (9,11))) (RL (3,7))) (RN (RL (3,11)) (RL (8,12)))) (RN (RN (RL (2,0)) (RL (8,0))) (RN (RL (3,19)) (RL (8,24))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D4 : BTree StP := BL []
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := levelEmpty
noncomputable def s13_G5x0 : List StP :=[([A,I,J,M,N],[2,9,1,7,5,6,3,8,4,10,17,12,15,11,18,13,16,14,19,20])]
noncomputable def s13_D5 : BTree StP :=(BL s13_G5x0)
set_option maxHeartbeats 0 in
theorem s13_C5x0 : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LL s13_B s13_W s13_I4 s13_C5x0)
theorem s13_L : LowN true s13_R s13_T 6 := lowSearchT s13_B s13_I5 48 (rfl)
def s14_T : Nat := 0x12121212121212121212121212121212
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := []
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  intro s hs; cases hs
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s14_t : Tabs := (0,6,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RL (1,3)) (RL (1,0))) (RL (4,6))) (RN (RN (RL (4,0)) (RL (4,5))) (RL (1,5)))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D0 : BTree StP := BL []
theorem s14_I0 : LevelNT true s14_T 0 s14_D0 := levelEmpty
noncomputable def s14_G1x0 : List StP :=[([be,ag],[2,1]),([aD,ai],[2,4])]
noncomputable def s14_D1 : BTree StP :=(BL s14_G1x0)
set_option maxHeartbeats 0 in
theorem s14_C1x0 : K true s14_T s14_t 0 s14_D0 s14_G1x0 = true := rfl
theorem s14_I1 : LevelNT true s14_T 1 s14_D1 := (LL s14_B s14_W s14_I0 s14_C1x0)
noncomputable def s14_G2x0 : List StP :=[([I,be,J],[3,2,1,4,0]),([aD,I,J],[1,2,4,3,0]),([A,I,ag],[3,5,6,1,0]),([ai,A,I],[5,6,3,1,0])]
noncomputable def s14_D2 : BTree StP :=(BL s14_G2x0)
set_option maxHeartbeats 0 in
theorem s14_C2x0 : K true s14_T s14_t 1 s14_D1 s14_G2x0 = true := rfl
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := (LL s14_B s14_W s14_I1 s14_C2x0)
noncomputable def s14_G3x0 : List StP :=[([A,I,J],[3,5,1,2,4,6,0])]
noncomputable def s14_D3 : BTree StP :=(BL s14_G3x0)
set_option maxHeartbeats 0 in
theorem s14_C3x0 : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := rfl
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LL s14_B s14_W s14_I2 s14_C3x0)
theorem s14_L : LowN true s14_R s14_T 4 := lowSearchT s14_B s14_I3 63 (rfl)
def s15_T : Nat := 0x120012001200120012001200120012
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s15_B s14_B s14_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[(1,0,1)])) (RL (0,[]))) (RL (0,[(2,0,1)]))) (RN (RL (0,[(1,1,2)])) (RL (0,[(3,1,2)]))))
def s15_t : Tabs := (5,8,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RL (1,0)) (RL (4,0))) (RN (RL (1,5)) (RL (4,5)))) (RN (RN (RL (1,3)) (RL (4,12))) (RN (RL (1,9)) (RL (4,6))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D3 : BTree StP := BL []
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := levelEmpty
noncomputable def s15_G4x0 : List StP :=[([A,I,J,M],[8,1,2,5,3,7,6,4,9,11,10,12,13])]
noncomputable def s15_D4 : BTree StP :=(BL s15_G4x0)
set_option maxHeartbeats 0 in
theorem s15_C4x0 : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := rfl
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LL s15_B s15_W s15_I3 s15_C4x0)
theorem s15_L : LowN true s15_R s15_T 5 := lowSearchT s15_B s15_I4 5 (rfl)
def s16_T : Nat := 0x123232001232320012323200123232
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,17,25),(4,5,21)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s16_B s15_B s15_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[(1,0,1)])) (RL (0,[(3,1,2)]))) (RN (RL (0,[(1,1,3)])) (RL (0,[])))) (RN (RN (RL (0,[(1,1,2)])) (RL (0,[(3,1,3)]))) (RL (0,[(2,0,1)]))))
def s16_t : Tabs := (7,14,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RL (1,0)) (RL (4,0))) (RN (RL (17,21)) (RL (9,25)))) (RN (RN (RL (12,8)) (RL (5,21))) (RL (20,21)))) (RN (RN (RN (RL (12,28)) (RL (4,6))) (RN (RL (17,25)) (RL (9,8)))) (RN (RN (RL (17,19)) (RL (9,11))) (RL (20,28))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D4 : BTree StP := BL []
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := levelEmpty
noncomputable def s16_G5x0 : List StP :=[([A,I,J,M,N],[10,1,12,9,5,7,8,6,14,2,13,4,3,11,15,18,16,19,17,20,21])]
noncomputable def s16_D5 : BTree StP :=(BL s16_G5x0)
set_option maxHeartbeats 0 in
theorem s16_C5x0 : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := rfl
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LL s16_B s16_W s16_I4 s16_C5x0)
theorem s16_L : LowN true s16_R s16_T 6 := lowSearchT s16_B s16_I5 48 (rfl)
def s17_T : Nat := 0x6ee06ee06ee06ee06ee06ee06ee06ee
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,3,11)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s17_B s6_B s6_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,11,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RN (RL (1,0)) (RL (6,4))) (RL (3,11))) (RN (RN (RL (10,14)) (RL (9,13))) (RL (5,4)))) (RN (RN (RN (RL (10,11)) (RL (9,11))) (RL (5,13))) (RN (RL (2,0)) (RL (6,14))))),RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D3 : BTree StP := BL []
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := levelEmpty
noncomputable def s17_G4x0 : List StP :=[([A,I,J,M],[4,1,10,2,3,11,7,8,6,9,5,12])]
noncomputable def s17_D4 : BTree StP :=(BL s17_G4x0)
set_option maxHeartbeats 0 in
theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := rfl
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LL s17_B s17_W s17_I3 s17_C4x0)
theorem s17_L : LowN true s17_R s17_T 5 := lowSearchT s17_B s17_I4 5 (rfl)
def s18_T : Nat := 0xecc0ecc0ecc0ecc0ecc0ecc0ecc0ecc
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := []
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  intro s hs; cases hs
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s18_t : Tabs := (0,12,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RL (10,0)) (RL (6,15))) (RL (2,4))) (RN (RN (RL (2,1)) (RL (9,12))) (RL (3,0)))) (RN (RN (RN (RL (10,15)) (RL (7,14))) (RL (2,8))) (RN (RN (RL (2,14)) (RL (9,5))) (RL (6,0))))),RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D2 : BTree StP := BL []
theorem s18_I2 : LevelNT true s18_T 2 s18_D2 := levelEmpty
noncomputable def s18_G3x0 : List StP :=[([A,I,J,M],[3,7,11,2,10,9,5,8,6,1,12,4])]
noncomputable def s18_D3 : BTree StP :=(BL s18_G3x0)
set_option maxHeartbeats 0 in
theorem s18_C3x0 : K true s18_T s18_t 2 s18_D2 s18_G3x0 = true := rfl
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := (LL s18_B s18_W s18_I2 s18_C3x0)
theorem s18_L : LowN true s18_R s18_T 4 := lowSearchT s18_B s18_I3 5 (rfl)
def s19_T : Nat := 0xae0c0c00ae0c0c00ae0c0c00ae0c0c
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,2,6),(3,17,25),(4,1,17)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3,4])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s19_B s18_B s18_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s19_t : Tabs := (1,18,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RN (RN (RL (10,27)) (RL (3,0))) (RL (18,27))) (RN (RL (17,24)) (RL (2,22)))) (RN (RN (RL (10,8)) (RL (2,1))) (RN (RL (17,9)) (RL (2,4))))) (RN (RN (RN (RN (RL (10,6)) (RL (3,6))) (RL (2,0))) (RN (RL (17,5)) (RL (2,26)))) (RN (RN (RL (11,26)) (RL (2,14))) (RN (RL (18,16)) (RL (2,7)))))),RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D3 : BTree StP := BL []
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := levelEmpty
noncomputable def s19_G4x0 : List StP :=[([A,I,J,M,N],[11,17,18,16,5,9,4,1,15,10,3,8,2,12,6,13,7,14,19])]
noncomputable def s19_D4 : BTree StP :=(BL s19_G4x0)
set_option maxHeartbeats 0 in
theorem s19_C4x0 : K true s19_T s19_t 3 s19_D3 s19_G4x0 = true := rfl
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := (LL s19_B s19_W s19_I3 s19_C4x0)
theorem s19_L : LowN true s19_R s19_T 5 := lowSearchT s19_B s19_I4 48 (rfl)
def s20_T : Nat := 0xba303000ba303000ba303000ba3030
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,0,4),(3,17,25),(4,1,17)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3,4])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s20_B s18_B s18_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s20_t : Tabs := (1,18,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RN (RN (RL (12,0)) (RL (5,0))) (RL (20,29))) (RN (RL (17,24)) (RL (4,28)))) (RN (RN (RL (12,29)) (RL (4,16))) (RN (RL (20,0)) (RL (4,7))))) (RN (RN (RN (RN (RL (12,14)) (RL (5,6))) (RL (4,1))) (RN (RL (17,9)) (RL (4,6)))) (RN (RN (RL (13,28)) (RL (4,2))) (RN (RL (20,22)) (RL (4,8)))))),RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D3 : BTree StP := BL []
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := levelEmpty
noncomputable def s20_G4x0 : List StP :=[([A,I,J,M,N],[18,15,10,17,5,9,4,3,12,14,2,8,16,1,11,7,6,13,19])]
noncomputable def s20_D4 : BTree StP :=(BL s20_G4x0)
set_option maxHeartbeats 0 in
theorem s20_C4x0 : K true s20_T s20_t 3 s20_D3 s20_G4x0 = true := rfl
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := (LL s20_B s20_W s20_I3 s20_C4x0)
theorem s20_L : LowN true s20_R s20_T 5 := lowSearchT s20_B s20_I4 48 (rfl)
def s21_T : Nat := 0xf220f220f220f220f220f220f220f22
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,0,8)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0x33333333333333333333333333333333,3,[0,2,3])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s21_B s7_B s7_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s21_t : Tabs := (1,7,s21_C.map (mkCut true s21_Z),(RN (RN (RN (RL (1,0)) (RL (5,13))) (RN (RL (1,7)) (RL (5,4)))) (RN (RN (RL (1,2)) (RL (5,3))) (RL (10,2)))),RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D2 : BTree StP := BL []
theorem s21_I2 : LevelNT true s21_T 2 s21_D2 := levelEmpty
noncomputable def s21_G3x0 : List StP :=[([A,I,J,M],[2,1,7,5,4,6,3,8])]
noncomputable def s21_D3 : BTree StP :=(BL s21_G3x0)
set_option maxHeartbeats 0 in
theorem s21_C3x0 : K true s21_T s21_t 2 s21_D2 s21_G3x0 = true := rfl
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := (LL s21_B s21_W s21_I2 s21_C3x0)
theorem s21_L : LowN true s21_R s21_T 4 := lowSearchT s21_B s21_I3 5 (rfl)
def s22_T : Nat := 0xf440f440f440f440f440f440f440f44
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,0,8)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0x55555555555555555555555555555555,3,[1,2,3])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s22_B s7_B s7_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s22_t : Tabs := (1,7,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RL (2,1)) (RL (6,14))) (RN (RL (2,4)) (RL (9,1)))) (RN (RN (RL (2,3)) (RL (6,7))) (RL (6,0)))),RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D2 : BTree StP := BL []
theorem s22_I2 : LevelNT true s22_T 2 s22_D2 := levelEmpty
noncomputable def s22_G3x0 : List StP :=[([A,I,J,M],[1,2,6,7,5,3,4,8])]
noncomputable def s22_D3 : BTree StP :=(BL s22_G3x0)
set_option maxHeartbeats 0 in
theorem s22_C3x0 : K true s22_T s22_t 2 s22_D2 s22_G3x0 = true := rfl
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := (LL s22_B s22_W s22_I2 s22_C3x0)
theorem s22_L : LowN true s22_R s22_T 4 := lowSearchT s22_B s22_I3 5 (rfl)
def stop_T : Nat := 0x23ae070c070c000023ae070c070c
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,2,6),(3,0,8),(4,33,49),(5,1,33)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xf0f00000f0f00000f0f00000f0f,7,[0,1,3,5]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1,2,3,4,5]),(0xffffffff00000000ffffffff00000000,6,[0,1,2,3,4]),(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3,5]),(0x55555555555555555555555555555555,6,[1,2,3,4,5]),(0xffff000000000000ffff,5,[0,1,2,3]),(0xffff000000000000ffff0000,5,[0,1,2,3]),(0xffff000000000000ffff00000000,5,[0,1,2,3]),(0x55555555000000005555555500000000,5,[1,2,3,4]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,5,[1,2,3,5]),(0x5050505050505050505050505050505,5,[1,3,4,5]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,1,2,4,5]),(0x33333333333333333333333333333333,5,[0,2,3,4,5]),(0xaaaa000000000000aaaa,4,[1,2,3]),(0xaa00aa00aa00aa00aa00aa00aa00aa,4,[1,2,4,5]),(0x22222222222222222222222222222222,4,[2,3,4,5])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s5_B s5_L rfl,mkSlice (w:=1) stop_B s9_B s9_L rfl,mkSlice (w:=32) stop_B s11_B s11_L rfl,mkSlice (w:=16) stop_B s13_B s13_L rfl,mkSlice (w:=0) stop_B s16_B s16_L rfl,mkSlice (w:=0) stop_B s12_B s12_L rfl,mkSlice (w:=16) stop_B s12_B s12_L rfl,mkSlice (w:=32) stop_B s10_B s10_L rfl,mkSlice (w:=32) stop_B s15_B s15_L rfl,mkSlice (w:=17) stop_B s15_B s15_L rfl,mkSlice (w:=0) stop_B s17_B s17_L rfl,mkSlice (w:=0) stop_B s19_B s19_L rfl,mkSlice (w:=0) stop_B s20_B s20_L rfl,mkSlice (w:=1) stop_B s14_B s14_L rfl,mkSlice (w:=1) stop_B s21_B s21_L rfl,mkSlice (w:=1) stop_B s22_B s22_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[(0,1,2),(1,1,2)])) (RL (0,[(3,1,2),(2,0,4)]))) (RL (15,[(3,0,1)]))) (RN (RL (1,[(2,0,2)])) (RL (0,[(0,0,2),(3,3,4)])))) (RN (RN (RN (RL (12,[(3,1,2)])) (RL (1,[(3,2,4)]))) (RL (0,[(2,0,2),(0,3,4),(1,1,5)]))) (RN (RL (4,[(3,3,4)])) (RL (0,[(2,0,1),(1,2,4)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (1,[(1,1,4)]))) (RL (0,[(0,1,3),(1,2,4)]))) (RN (RL (0,[(3,2,3)])) (RL (0,[(1,0,1),(1,2,4),(0,3,5)])))) (RN (RN (RL (0,[(1,1,2),(1,3,4)])) (RL (0,[(3,2,3),(1,1,4)]))) (RN (RL (0,[(1,2,3),(0,0,4)])) (RL (0,[(2,1,3),(2,0,4)])))))) (RN (RN (RN (RN (RN (RL (11,[])) (RL (9,[]))) (RL (0,[(0,1,2),(0,3,4)]))) (RN (RL (0,[(0,1,2),(1,3,4)])) (RL (0,[(0,0,3),(2,2,4)])))) (RN (RN (RN (RL (1,[(0,0,2),(1,0,2),(3,1,6)])) (RL (6,[(0,0,3)]))) (RL (0,[(2,2,3),(2,1,4)]))) (RN (RL (0,[(1,0,1)])) (RL (0,[(2,0,2),(2,1,4)]))))) (RN (RN (RN (RN (RL (0,[])) (RL (1,[(3,0,4),(2,2,5)]))) (RL (0,[(1,1,2),(1,3,4),(0,0,5)]))) (RN (RL (0,[(2,0,3)])) (RL (0,[(1,1,2),(0,0,4)])))) (RN (RN (RL (1,[(0,0,2),(1,0,2)])) (RL (0,[(0,0,1),(2,2,4)]))) (RN (RL (0,[(2,2,3),(1,1,4)])) (RL (0,[(3,0,1),(3,2,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(3,1,3),(2,2,4)]))) (RL (0,[(0,0,1)]))) (RN (RL (1,[(3,3,4)])) (RL (0,[(0,0,3),(1,2,4)])))) (RN (RN (RN (RL (0,[(0,1,2),(1,1,2),(3,4,5)])) (RL (5,[(0,0,3)]))) (RL (0,[(2,1,2),(3,3,4)]))) (RN (RL (0,[(0,1,3)])) (RL (0,[(2,0,1)]))))) (RN (RN (RN (RN (RL (0,[(3,1,2)])) (RL (1,[(2,2,4)]))) (RL (0,[(0,2,3),(1,1,4)]))) (RN (RL (14,[(2,0,1)])) (RL (0,[(1,0,1),(3,2,4)])))) (RN (RN (RL (0,[(1,2,3)])) (RL (1,[(0,0,2),(1,3,5)]))) (RN (RL (0,[(2,1,2),(0,3,4)])) (RL (0,[(3,0,1),(2,2,4)])))))) (RN (RN (RN (RN (RN (RL (12,[])) (RL (1,[(0,2,4)]))) (RL (0,[(0,1,2),(2,0,4)]))) (RN (RL (0,[(1,1,2),(3,3,4)])) (RL (0,[(0,1,2),(3,1,2)])))) (RN (RN (RL (1,[(1,0,2),(3,1,5)])) (RL (0,[(3,1,2),(3,3,4)]))) (RN (RL (0,[(1,1,3),(0,0,4)])) (RL (0,[(2,1,2),(2,0,4)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (1,[(3,2,4),(1,0,5)]))) (RL (0,[(1,1,2),(3,1,2)]))) (RN (RL (0,[(2,2,3)])) (RL (0,[(1,1,3),(0,2,4)])))) (RN (RN (RL (7,[])) (RL (0,[(0,0,2),(1,1,4)]))) (RN (RL (0,[(3,0,2)])) (RL (0,[(3,0,2),(2,3,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(3,1,2),(2,3,4)]))) (RL (0,[(0,0,1),(0,2,4)]))) (RN (RL (1,[(3,0,2)])) (RL (0,[(0,0,3),(1,1,4)])))) (RN (RN (RN (RL (14,[])) (RL (5,[(0,0,1)]))) (RL (0,[(2,0,2)]))) (RN (RL (0,[(0,0,1),(3,2,4)])) (RL (0,[(2,0,1),(2,2,4)]))))) (RN (RN (RN (RN (RL (0,[(0,1,2)])) (RL (1,[(1,2,4)]))) (RL (0,[(0,1,3),(2,2,4)]))) (RN (RL (13,[])) (RL (0,[(1,0,1),(2,2,4)])))) (RN (RN (RL (0,[(1,1,3)])) (RL (10,[]))) (RN (RL (0,[(1,2,3),(3,1,4)])) (RL (0,[(2,2,3),(2,0,4)])))))) (RN (RN (RN (RN (RN (RL (0,[(1,1,2)])) (RL (1,[(0,0,4)]))) (RL (0,[(0,1,2),(1,3,4),(0,0,5)]))) (RN (RL (0,[(0,1,2),(2,3,4)])) (RL (0,[(0,1,2),(2,1,2)])))) (RN (RN (RL (1,[(1,0,2)])) (RL (0,[(3,0,1),(0,2,4)]))) (RN (RL (0,[(1,0,2)])) (RL (0,[(2,1,2),(1,3,4)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (1,[(3,0,4)]))) (RL (0,[(1,1,2),(2,1,2)]))) (RN (RL (0,[(2,1,3)])) (RL (0,[(1,1,2),(3,0,4)])))) (RN (RN (RL (0,[(2,1,2),(3,1,2)])) (RL (0,[(0,0,1),(3,3,4)]))) (RN (RL (0,[(3,0,1)])) (RL (0,[(3,0,2),(2,1,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(3,2,3),(2,1,4)]))) (RL (0,[(0,0,2)]))) (RN (RL (0,[(0,0,3)])) (RL (0,[(0,0,3),(2,1,4)])))) (RN (RN (RN (RL (0,[(1,1,2),(2,3,4)])) (RL (6,[(0,0,1)]))) (RL (0,[(2,1,3),(2,2,4)]))) (RN (RL (0,[(0,2,3)])) (RL (0,[(2,0,2),(1,1,4)]))))) (RN (RN (RN (RN (RL (0,[(2,1,2)])) (RL (1,[(3,0,4),(1,2,5)]))) (RL (0,[(0,2,3),(2,1,4)]))) (RN (RL (0,[(1,1,2),(0,3,4)])) (RL (0,[(1,0,2),(3,1,4)])))) (RN (RN (RL (0,[(2,0,1),(3,2,4)])) (RL (0,[(0,0,1),(1,2,4)]))) (RN (RL (0,[(2,1,3),(1,2,4)])) (RL (0,[(3,0,1),(2,3,4)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (1,[(1,0,4)]))) (RL (0,[(0,1,2),(3,3,4)]))) (RN (RL (0,[(2,0,1),(0,2,4)])) (RL (0,[(1,0,1),(1,2,4)])))) (RN (RN (RL (15,[])) (RL (0,[(3,1,3),(1,2,4)]))) (RN (RL (0,[(1,1,3),(3,2,4)])) (RL (0,[(2,1,2),(2,3,4)]))))) (RN (RN (RN (RN (RL (11,[(2,1,2)])) (RL (1,[(3,2,4),(2,0,5)]))) (RL (0,[(2,0,1),(0,3,4),(1,2,5)]))) (RN (RL (0,[(3,1,3)])) (RL (0,[(1,2,3),(0,1,4)])))) (RN (RN (RL (1,[(0,0,2)])) (RL (0,[(0,0,2),(2,1,4)]))) (RN (RL (0,[(3,1,2),(0,3,4)])) (RL (0,[(3,1,2),(1,3,4)])))))))))
def stop_t : Tabs := (149,200,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (2,0)) (RL (37,47))) (RN (RL (34,51)) (RL (19,6)))) (RN (RN (RL (35,42)) (RL (18,14))) (RL (40,58)))) (RN (RN (RN (RL (8,12)) (RL (24,14))) (RL (9,57))) (RN (RN (RL (34,6)) (RL (41,46))) (RL (39,44))))) (RN (RN (RN (RN (RL (34,42)) (RL (10,56))) (RL (40,44))) (RN (RN (RL (8,14)) (RL (41,32))) (RL (26,56)))) (RN (RN (RN (RL (19,27)) (RL (35,11))) (RL (9,0))) (RN (RN (RL (2,38)) (RL (33,5))) (RL (40,50)))))) (RN (RN (RN (RN (RN (RL (8,0)) (RL (40,0))) (RN (RL (37,36)) (RL (37,1)))) (RN (RN (RL (10,43)) (RL (33,17))) (RL (26,16)))) (RN (RN (RN (RL (2,7)) (RL (40,48))) (RL (25,11))) (RN (RN (RL (18,22)) (RL (18,42))) (RL (10,16))))) (RN (RN (RN (RN (RL (2,6)) (RL (39,49))) (RL (33,47))) (RN (RN (RL (3,0)) (RL (33,13))) (RL (35,47)))) (RN (RN (RN (RL (26,11)) (RL (33,61))) (RL (34,43))) (RN (RN (RL (10,12)) (RL (45,49))) (RL (2,58))))))) (RN (RN (RN (RN (RN (RN (RL (3,11)) (RL (10,58))) (RN (RL (34,0)) (RL (24,58)))) (RN (RN (RL (2,14)) (RL (25,50))) (RL (33,55)))) (RN (RN (RN (RL (2,50)) (RL (33,57))) (RL (33,43))) (RN (RN (RL (2,1)) (RL (10,28))) (RL (33,36))))) (RN (RN (RN (RN (RL (9,11)) (RL (39,1))) (RL (37,5))) (RN (RN (RL (26,42)) (RL (45,32))) (RL (33,0)))) (RN (RN (RN (RL (10,0)) (RL (10,22))) (RL (8,42))) (RN (RN (RL (45,13)) (RL (40,36))) (RL (41,57)))))) (RN (RN (RN (RN (RN (RL (34,38)) (RL (9,1))) (RN (RL (45,61)) (RL (40,14)))) (RN (RN (RL (8,11)) (RL (39,15))) (RL (39,32)))) (RN (RN (RN (RL (3,6)) (RL (18,11))) (RL (2,54))) (RN (RN (RL (18,6)) (RL (2,17))) (RL (24,50))))) (RN (RN (RN (RN (RL (40,56)) (RL (10,46))) (RL (2,51))) (RN (RN (RL (2,42)) (RL (35,46))) (RL (35,51)))) (RN (RN (RN (RL (25,27)) (RL (37,44))) (RL (2,12))) (RN (RN (RL (37,38)) (RL (10,48))) (RL (34,54)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (33,32)) (RL (39,51))) (RN (RL (25,29)) (RL (2,23)))) (RN (RN (RL (19,23)) (RL (18,7))) (RL (8,6)))) (RN (RN (RN (RL (18,50)) (RL (25,56))) (RL (33,51))) (RN (RN (RL (10,14)) (RL (9,12))) (RL (45,38))))) (RN (RN (RN (RN (RL (34,50)) (RL (19,51))) (RL (24,16))) (RN (RN (RL (40,32)) (RL (45,1))) (RL (33,46)))) (RN (RN (RN (RL (39,47)) (RL (45,43))) (RL (25,17))) (RN (RN (RL (10,6)) (RL (34,12))) (RL (41,43)))))) (RN (RN (RN (RN (RN (RL (33,49)) (RL (8,4))) (RN (RL (2,16)) (RL (39,5)))) (RN (RN (RL (39,55)) (RL (33,4))) (RL (3,1)))) (RN (RN (RN (RL (33,1)) (RL (8,48))) (RL (26,58))) (RN (RN (RL (3,27)) (RL (19,56))) (RL (18,56))))) (RN (RN (RN (RN (RL (24,56)) (RL (10,1))) (RL (19,17))) (RN (RN (RL (19,11)) (RL (34,44))) (RL (26,30)))) (RN (RN (RN (RL (10,27)) (RL (34,36))) (RL (34,58))) (RN (RN (RL (33,48)) (RL (10,4))) (RL (33,53))))))) (RN (RN (RN (RN (RN (RN (RL (10,42)) (RL (33,7))) (RN (RL (18,16)) (RL (25,57)))) (RN (RN (RL (39,7)) (RL (3,16))) (RL (8,1)))) (RN (RN (RN (RL (34,32)) (RL (40,43))) (RL (34,48))) (RN (RN (RL (41,42)) (RL (10,32))) (RL (10,15))))) (RN (RN (RN (RN (RL (40,42)) (RL (39,43))) (RL (2,4))) (RN (RN (RL (45,44)) (RL (8,58))) (RL (35,32)))) (RN (RN (RN (RL (19,50)) (RL (33,59))) (RL (3,51))) (RN (RN (RL (2,32)) (RL (45,15))) (RL (8,32)))))) (RN (RN (RN (RN (RN (RL (10,11)) (RL (9,13))) (RN (RL (33,44)) (RL (45,5)))) (RN (RN (RL (45,47)) (RL (40,12))) (RL (41,47)))) (RN (RN (RN (RL (2,11)) (RL (33,15))) (RL (24,28))) (RN (RN (RL (2,22)) (RL (3,22))) (RL (34,56))))) (RN (RN (RN (RN (RL (26,27)) (RL (19,49))) (RL (3,7))) (RN (RN (RL (26,50)) (RL (40,38))) (RL (37,49)))) (RN (RN (RN (RL (39,38)) (RL (18,1))) (RL (37,53))) (RN (RN (RL (18,0)) (RL (19,59))) (RL (35,43))))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D2 : BTree StP := BL []
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := levelEmpty
noncomputable def stop_G3x0 : List StP :=[([O,aE,af,B],[116,108,35,27,60,67,62,24,4,2,8,153,47]),([O,bU,af,B],[51,2,1,50,20,8,152,47])]
noncomputable def stop_D3 : BTree StP :=(BL stop_G3x0)
set_option maxHeartbeats 0 in
theorem stop_C3x0 : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LL stop_B stop_W stop_I2 stop_C3x0)
noncomputable def stop_G4x0 : List StP :=[([O,A,X,aC,B],[160,164,35,27,70,64,60,67,33,93,62,8,28,37,6,3,9,4,19]),([O,aB,X,N,B],[116,89,35,27,70,64,60,67,33,24,29,30,163,37,85,94,48,47,43,19]),([O,aL,X,N,B],[21,45,35,27,70,64,60,67,106,24,29,30,28,37,46,54,48,47,43,19]),([O,A,X,bk,B],[21,23,35,58,84,1,87,67,106,24,62,65,28,79,6,3,77,4,19]),([O,A,X,cc,B],[183,164,109,117,84,1,87,67,106,24,62,65,28,79,6,3,77,4,19])]
noncomputable def stop_G4x1 : List StP :=[([O,ae,A,af,B],[155,1,21,23,56,27,57,49,151,103,3,99,181,48,62,65,28,37,152,19]),([O,bM,A,N,B],[58,1,21,23,56,55,60,49,24,106,54,46,47,48,29,30,28,37,43,19]),([an,ad,O,A,X],[4,20,80,79,28,125,137,65,107,94,3,77,9]),([O,A,X,bw,B],[51,45,109,83,82,84,87,20,19,106,93,65,62,92,3,4])]
noncomputable def stop_G4x2 : List StP :=[([bI,A,X,N,B],[51,45,35,27,70,64,60,67,175,24,29,30,28,166,46,54,48,47,43,19]),([O,bU,X,N,B],[51,2,1,110,20,16,6,77,22,86,0]),([O,bT,X,N,B],[51,45,35,27,70,64,60,67,106,24,29,30,28,107,46,54,48,47,43,19])]
noncomputable def stop_G4x3 : List StP :=[]
noncomputable def stop_G4x4 : List StP :=[([aE,I,J,M,aO],[63,39,166,116,159,24,62,79,76,41,5,167,84,82,112,87,150,47])]
noncomputable def stop_G4x5 : List StP :=[([bn,O,A,X,B],[82,84,65,62,9,22,51,45,35,27,87,20,19,2,8,4]),([bo,O,A,X,B],[82,84,30,29,94,3,131,43,51,45,109,83,87,20,19,33,93,92,4]),([ay,O,A,X,B],[95,5,30,29,94,3,81,43,51,45,41,61,87,186,33,39,28,79,48,125]),([ad,O,A,X,al],[60,127,65,107,152,3,22,10,51,45,26,87,20,9,28,79])]
noncomputable def stop_G4x6 : List StP :=[([aw,O,A,X,B],[98,1,30,29,54,11,19,43,21,23,35,58,60,49,33,24,28,37,48,47]),([aR,O,A,X,B],[55,1,30,29,54,46,19,43,21,23,35,58,60,49,106,24,28,37,48,47]),([bG,O,A,X,B],[82,1,30,29,54,46,19,43,160,108,161,101,60,20,18,106,24,138,4])]
noncomputable def stop_G4x7 : List StP :=[([aE,J,Y,af,B],[115,116,63,108,62,24,4,2,8,76,7,50,70,27,1,67,153,47,0]),([bH,O,A,af,B],[1,151,46,6,10,18,22,116,2,8,0])]
noncomputable def stop_G4x8 : List StP :=[([bK,A,X,N,B],[51,45,104,27,70,64,60,22,33,24,29,30,28,37,46,54,48,47,43,19]),([O,A,af,B,aF],[51,45,70,64,143,20,1,62,93,4,2,8,46,153,6,18,201,0]),([O,A,X,aO,B],[51,45,35,27,84,82,60,67,2,8,6,10,3,152,22,19,201])]
noncomputable def stop_G4x9 : List StP :=[([O,aE,X,N,B],[116,108,35,27,70,64,60,67,33,24,29,30,18,2,8,6,9,4,0]),([O,aA,X,N,B],[21,45,35,27,70,64,60,67,33,24,29,30,28,37,46,54,48,47,43,19]),([O,cB,A,N,B],[83,1,142,108,117,82,60,20,4,24,106,54,46,138,29,30]),([aQ,ad,O,A,X],[4,1,79,28,125,137,82,67,65,107,152,3,77,2,8])]
noncomputable def stop_G4x10 : List StP :=[([A,bW,X,N,B],[51,45,33,24,29,30,28,37,35,27,70,64,60,22,46,54,48,47,43,19]),([ad,aW,O,A,X],[19,10,22,9,3,20,92,51,45,77]),([O,bV,X,N,B],[2,16,35,27,70,64,60,67,46,54,48,47,43,19])]
noncomputable def stop_D4 : BTree StP :=(BN (BN (BN (BN (BL stop_G4x0) (BL stop_G4x1)) (BL stop_G4x2)) (BN (BL stop_G4x3) (BN (BN (BL stop_G4x4) (BN (BL stop_G4x5) (BL stop_G4x6))) (BL stop_G4x7)))) (BN (BL stop_G4x8) (BN (BL stop_G4x9) (BL stop_G4x10))))
set_option maxHeartbeats 0 in
theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C4x1 : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C4x2 : K true stop_T stop_t 3 stop_D3 stop_G4x2 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C4x3 : K true stop_T stop_t 3 stop_D3 stop_G4x3 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C4x4 : K true stop_T stop_t 3 stop_D3 stop_G4x4 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C4x5 : K true stop_T stop_t 3 stop_D3 stop_G4x5 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C4x6 : K true stop_T stop_t 3 stop_D3 stop_G4x6 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C4x7 : K true stop_T stop_t 3 stop_D3 stop_G4x7 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C4x8 : K true stop_T stop_t 3 stop_D3 stop_G4x8 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C4x9 : K true stop_T stop_t 3 stop_D3 stop_G4x9 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C4x10 : K true stop_T stop_t 3 stop_D3 stop_G4x10 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LN (LN (LN (LL stop_B stop_W stop_I3 stop_C4x0) (LL stop_B stop_W stop_I3 stop_C4x1)) (LL stop_B stop_W stop_I3 stop_C4x2)) (LN (LL stop_B stop_W stop_I3 stop_C4x3) (LN (LN (LL stop_B stop_W stop_I3 stop_C4x4) (LN (LL stop_B stop_W stop_I3 stop_C4x5) (LL stop_B stop_W stop_I3 stop_C4x6))) (LL stop_B stop_W stop_I3 stop_C4x7)))) (LN (LL stop_B stop_W stop_I3 stop_C4x8) (LN (LL stop_B stop_W stop_I3 stop_C4x9) (LL stop_B stop_W stop_I3 stop_C4x10))))
noncomputable def stop_G5x0 : List StP :=[([O,A,X,af,B],[2,1,8,78,46,50,6,10,22,4,20,3,201,216,243,0]),([ao,O,A,X,N,B],[42,174,171,72,9,157,121,18,51,45,35,27,70,64,143,133,52,24,29,30,182,37,46,54,105,47,43,81]),([aJ,O,A,X,N,B],[20,103,72,77,99,141,22,51,45,35,27,70,64,57,67,33,24,29,30,28,37,46,54,48,47,43,19]),([aU,O,A,I,N,B],[58,35,24,72,77,3,25,9,21,23,41,27,56,55,57,49,63,39,29,30,28,37,85,99,105,91,43,19,201]),([an,ad,O,A,I,M],[4,73,80,79,28,172,137,125,48,65,107,99,139,157,170,63,39,72,24,11,3,0]),([cl,O,A,I,N,B],[140,13,24,72,77,3,25,9,100,89,98,27,155,130,57,133,63,39,29,30,28,37,85,99,105,91,43,19,201])]
noncomputable def stop_G5x1 : List StP :=[([aQ,O,A,X,N,B],[1,2,16,77,25,6,4,10,22,20,67,201,0])]
noncomputable def stop_G5x2 : List StP :=[([aS,O,A,X,N,B],[102,2,77,99,141,139,132,21,45,35,27,70,64,60,67,33,24,29,30,28,37,46,54,48,47,43,19]),([O,bS,A,X,N,B],[102,1,8,45,110,20,2,9,77,111,6,138,22,30,4,46])]
noncomputable def stop_G5x3 : List StP :=[([A,X,aG,Y,N,B],[175,24,23,21,51,45,29,30,28,166,58,35,27,46,54,48,47,76,13,34,7,70,64,60,67,43,19,0]),([bI,A,I,M,N,B],[21,23,41,1,35,5,56,55,57,49,177,39,72,24,29,30,28,166,11,3,31,12,25,9,43,19,0]),([O,cJ,I,M,N,B],[21,178,41,1,35,5,56,55,57,49,63,39,72,24,29,30,146,37,11,9,31,12,15,6,22,14,217])]
noncomputable def stop_G5x4 : List StP :=[([cq,A,I,M,N,B],[21,23,104,1,35,5,56,55,57,49,52,39,72,24,29,30,28,37,11,3,31,12,25,9,43,19,217]),([O,A,X,N,B,as],[51,45,41,61,70,64,143,186,95,5,33,39,29,30,163,37,8,85,94,48,91,3,43,81,6,18,221,201,0]),([O,A,X,N,B,aP],[21,23,35,58,56,55,60,49,1,106,24,29,30,28,37,8,46,54,48,47,43,19,6,22,221,201,0]),([O,bT,I,M,N,B],[21,23,41,1,35,5,56,55,57,49,63,39,72,24,29,30,28,107,11,3,31,12,25,9,43,19,0])]
noncomputable def stop_G5x5 : List StP :=[([O,A,X,Y,af,B],[21,23,145,155,1,56,55,57,49,2,8,3,48,181,141,99,132,139,165,19,0]),([O,A,I,M,af,B],[21,23,145,1,161,5,56,55,57,49,63,103,72,151,62,65,28,37,31,46,6,11,4,22,3,201]),([ad,O,A,X,I,B],[147,149,65,62,94,3,6,10,4,21,23,26,98,1,87,7,14,9,63,103,92,11]),([O,ae,A,X,N,B],[50,34,7,72,103,3,141,99,132,139,106,8,2,16,6,77,22,86,0]),([bJ,O,A,X,N,B],[102,8,77,25,6,111,22,138,51,2,1,9,10,4]),([ad,ac,O,A,I,B],[3,26,147,127,65,62,97,11,77,4,9,21,23,87,7,19,12,92,201]),([O,A,I,bg,N,B],[21,23,41,1,35,5,56,55,57,49,106,39,33,24,29,30,28,37,11,3,31,77,25,9,43,19,201]),([O,A,bd,M,N,B],[21,23,41,1,35,5,56,55,60,49,52,39,106,24,29,30,28,37,11,3,31,12,25,77,43,19,201]),([O,A,I,M,bi,B],[21,23,41,1,161,155,56,55,57,49,63,39,72,151,62,65,28,107,12,9,11,46,4,19,216]),([O,A,bu,M,N,B],[21,23,41,1,35,5,56,55,143,67,52,39,72,24,29,30,146,37,11,3,31,12,25,4,47,14,201])]
noncomputable def stop_G5x6 : List StP :=[([O,ae,A,I,N,B],[58,35,21,23,98,95,56,55,57,49,24,33,11,3,25,9,114,113,29,30,28,37,120,121,118,119,43,19,201]),([O,A,I,M,bh,B],[21,23,145,70,35,5,127,130,87,168,63,103,72,24,62,65,28,79,12,9,85,3,4,81,217]),([O,A,I,M,bk,B],[21,23,41,70,35,58,127,130,87,22,131,63,39,72,24,62,65,12,9,11,3,0]),([O,A,I,M,cc,B],[194,184,104,70,109,155,127,13,87,49,63,39,72,24,62,65,28,79,12,9,11,3,4,22,19,0]),([O,A,bx,M,N,B],[51,45,41,61,95,5,70,64,60,168,63,39,72,93,29,30,146,37,11,9,31,12,15,6,22,14,201])]
noncomputable def stop_G5x7 : List StP :=[([O,A,I,M,aC,B],[162,184,41,1,35,5,56,55,57,49,52,148,72,93,62,8,28,37,12,9,11,3,43,19,0]),([A,J,Y,af,B,aF],[23,21,51,45,62,93,4,2,8,46,76,7,53,70,64,1,20,153,6,18,201,0]),([A,X,bX,Y,N,B],[33,24,23,21,72,45,29,30,28,37,58,35,27,46,54,48,47,76,13,53,7,70,64,60,67,43,19,201]),([O,aL,I,M,N,B],[21,23,41,1,35,5,56,55,57,49,63,39,72,24,29,30,28,37,11,3,31,12,25,9,43,19,0]),([O,cI,I,M,N,B],[21,23,41,1,35,5,56,55,57,49,63,39,72,24,29,30,28,37,12,3,10,15,59,18,216]),([O,aB,I,M,N,B],[116,178,41,1,35,5,56,55,57,49,63,39,72,24,29,30,146,37,11,9,31,12,15,6,18,4,0])]
noncomputable def stop_G5x8 : List StP :=[([cp,A,I,M,N,B],[21,23,41,1,35,5,56,55,57,49,177,39,72,24,29,30,28,37,11,3,31,12,25,9,43,19,216]),([ad,O,ab,A,M,B],[82,84,11,40,65,62,94,3,77,4,51,45,87,20,19,12,9,92,201])]
noncomputable def stop_G5x9 : List StP :=[([ad,O,A,X,M,B],[82,84,65,62,97,11,6,15,4,51,45,40,95,5,87,20,19,12,72,171,81,3]),([aw,O,A,I,M,B],[55,56,30,29,99,11,54,46,19,43,21,23,104,64,35,5,57,49,63,103,72,24,28,37,31,3,12,9,0]),([aR,O,A,I,M,B],[55,56,30,29,99,85,54,46,19,43,21,23,41,61,35,58,57,49,63,39,72,24,28,37,11,3,12,9,0]),([bG,O,A,I,M,B],[130,13,30,29,99,85,54,46,19,43,162,193,145,64,161,74,57,7,14,63,39,72,24,138,11,3,0])]
noncomputable def stop_G5x10 : List StP :=[([O,ba,A,X,N,B],[1,34,50,20,8,9,25,141,99,132,139,62,10,2,4,138]),([ad,O,A,X,Y,B],[130,127,65,62,94,3,6,10,4,21,23,26,1,87,7,19,9,72,103,92,77,0]),([ad,O,A,I,M,al],[130,127,65,107,132,10,15,22,21,23,41,1,35,5,87,7,14,52,39,33,24,92,11,3,0]),([ay,O,A,I,M,B],[130,127,30,29,99,85,157,3,81,43,21,23,41,1,109,74,87,168,63,39,72,93,28,79,11,54,12,9,0])]
noncomputable def stop_G5x11 : List StP :=[([aE,I,J,M,af,B],[63,31,115,116,159,46,62,65,14,2,8,76,145,5,20,68,73,53,74,18,19,0]),([A,I,J,M,aO,aF],[51,45,23,21,100,89,62,37,8,22,76,199,42,167,84,82,36,112,143,4,6,3,19,0]),([aE,X,J,Y,N,B],[33,24,115,116,63,108,29,30,18,2,8,58,35,27,6,9,4,76,53,7,10,1,67,0]),([aA,X,J,Y,N,B],[33,24,23,21,63,45,29,30,28,37,58,35,27,46,54,48,47,76,13,53,7,70,64,60,67,43,19,0]),([O,ae,A,Y,N,B],[58,35,21,23,27,56,55,57,49,24,33,54,46,47,48,106,8,2,16,6,10,152,22,18,201]),([A,X,bZ,Y,N,B],[33,24,23,21,51,45,29,30,28,37,58,35,27,46,54,48,47,76,13,53,7,70,64,132,67,43,19,201]),([O,aX,A,M,N,B],[61,41,51,45,35,27,70,64,57,67,39,63,77,11,31,12,72,24,29,30,28,37,46,54,48,47,43,19,201])]
noncomputable def stop_G5x12 : List StP :=[([O,ae,A,M,N,B],[61,1,21,23,95,98,56,55,57,49,39,103,3,11,31,12,113,114,29,30,28,37,121,120,119,118,43,19,201])]
noncomputable def stop_G5x13 : List StP :=[([bQ,A,X,J,N,B],[51,45,128,9,76,1,68,20,23,21,29,30,28,107,26,25,55,56,49,57,43,19,0]),([A,X,J,Y,aO,B],[2,8,69,6,10,58,35,27,3,153,22,76,7,112,36,19,201,0]),([bH,O,A,X,N,B],[1,2,3,6,10,22,18,8,77,50,27,4,221,0]),([aW,O,A,X,N,B],[20,2,77,9,6,10,4,8,60,22,1,25,221,0]),([ad,O,A,X,B],[1,6,20,10,8,2,3,77,4,102,50,19,9,92,131,201,0])]
noncomputable def stop_G5x14 : List StP :=[([O,az,A,X,N,B],[1,78,50,20,2,9,128,10,6,22,28,18,8,25,4,0]),([A,bW,I,M,N,B],[21,23,52,39,33,24,29,30,28,37,41,1,35,5,56,55,57,22,11,3,31,12,25,9,43,19,0]),([O,A,X,N,B,aF],[51,45,109,83,70,64,143,20,1,33,93,29,30,4,2,8,6,9,48,3,86,18,221,201,0]),([O,A,X,N,B,aq],[21,23,35,58,56,55,60,49,98,1,33,24,29,30,28,37,8,46,54,48,47,11,43,19,6,119,221,201,0]),([O,bV,I,M,N,B],[2,16,41,1,35,5,56,55,57,49,11,3,31,12,25,9,43,19,0]),([aQ,ad,O,A,I,M],[4,13,79,28,172,137,125,48,130,49,65,107,132,139,173,170,2,8,104,20,109,140,11,3,0])]
noncomputable def stop_G5x15 : List StP :=[([bn,A,X,J,Y,B],[65,62,9,126,112,82,84,22,2,8,69,58,35,27,48,47,76,13,7,150,20,1,0]),([bo,A,X,J,Y,B],[30,29,94,3,126,112,82,84,131,43,33,93,23,21,51,45,28,79,140,109,83,48,125,76,13,7,150,20,1,0]),([ay,A,X,J,Y,B],[30,29,94,3,98,95,82,5,81,43,33,39,23,21,51,45,28,79,61,41,101,48,125,76,13,7,124,20,1,0])]
noncomputable def stop_G5x16 : List StP :=[([aw,A,X,J,Y,B],[30,29,54,11,95,98,82,1,19,43,33,24,23,21,100,89,28,37,58,35,101,48,47,134,13,7,60,20,5,0]),([O,A,X,bY,N,B],[51,45,35,27,20,70,64,1,18,67,106,24,8,2,16,9,77,25,10,6,22,4]),([aR,A,X,J,Y,B],[30,29,54,46,56,55,82,1,19,43,33,24,23,21,160,108,28,37,58,35,101,48,47,158,13,7,60,20,4,0]),([ch,A,I,J,M,N],[37,28,91,1,57,49,47,5,19,43,52,39,23,21,33,24,29,30,61,41,124,26,85,97,55,56,25])]
noncomputable def stop_G5x17 : List StP :=[([O,bp,A,X,N,B],[1,20,78,50,8,2,9,6,18,30,25,3,4,47,131,201,0]),([O,ap,A,X,N,B],[20,176,51,45,35,27,70,64,57,67,103,63,129,99,120,118,33,24,29,30,28,37,46,54,48,47,43,19]),([O,aA,I,M,N,B],[21,23,41,1,35,5,56,55,57,49,63,39,72,24,29,30,28,37,12,3,10,15,14,36,0])]
noncomputable def stop_G5x18 : List StP :=[([ad,ae,A,J,M,B],[82,84,65,62,126,112,120,121,4,51,45,76,61,3,5,144,137,23,21,113,114,28,79,98,95,19,7,13,81]),([ad,ae,A,J,Y,B],[3,9,65,62,126,112,156,27,129,4,26,1,23,21,28,79,19,7,13]),([A,X,bw,J,Y,B],[33,93,65,62,23,21,51,45,28,79,3,140,109,83,153,19,4,126,112,82,84,76,7,13,1,20,0]),([O,A,I,bC,N,B],[21,23,98,1,35,58,56,55,57,49,63,103,72,24,29,30,28,37,12,3,10,15,22,86,201])]
noncomputable def stop_G5x19 : List StP :=[([an,O,A,X,N,B],[20,34,2,16,9,25,6,4,58,22,201,0]),([ad,aW,O,A,I,M],[14,15,36,7,92,21,23,41,1,35,5,63,39,72,24,11,3,0]),([O,cv,A,M,N,B],[20,17,51,45,95,27,70,64,57,67,39,63,77,11,31,12,72,24,29,30,28,37,46,54,48,47,43,19,201])]
noncomputable def stop_G5x20 : List StP :=[([au,O,A,X,N,B],[1,78,8,9,25,10,22,27,20,6,4,2,37,19,201,0]),([ad,A,X,J,al,Y],[65,107,94,3,22,38,9,23,21,28,79,51,45,26,27,19,7,13,1,20,0]),([an,ad,A,X,J,Y],[4,79,28,125,137,87,7,80,1,65,107,94,3,22,10,9,63,108,58,83,20,0])]
noncomputable def stop_G5x21 : List StP :=[([bK,A,I,M,N,B],[21,23,104,1,35,5,56,55,57,22,52,39,33,24,29,30,28,37,11,3,31,12,25,9,43,19,0]),([ae,A,J,Y,af,B],[151,46,32,13,50,1,6,10,18,75,2,117,0]),([bM,A,J,Y,N,B],[24,33,35,58,83,1,54,46,47,48,23,21,142,108,29,30,28,37,158,13,53,7,117,82,60,20,4,18,0]),([O,A,bv,I,N,B],[21,23,35,5,41,1,56,55,57,49,33,24,63,39,29,30,28,37,3,11,25,9,31,4,91,18,201])]
noncomputable def stop_G5x22 : List StP :=[([A,X,J,b0,N,B],[33,24,23,21,51,45,29,30,28,37,154,104,27,46,54,48,47,76,13,34,7,70,64,60,22,43,19,0]),([bL,A,X,Y,N,B],[21,23,35,58,13,20,53,7,33,24,8,2,16,83,46,54,48,47,10,6,75,18,201]),([A,X,J,Y,bk,B],[33,24,23,21,183,164,62,65,28,79,58,35,117,6,3,9,158,13,7,10,150,67,4,19,0]),([A,cQ,J,Y,N,B],[33,24,23,21,51,45,29,30,28,37,58,35,20,27,46,54,48,47,76,77,55,56,49,57,70,64,180,67,43,19])]
noncomputable def stop_G5x23 : List StP :=[([A,X,J,Y,aC,B],[33,93,115,162,160,164,62,8,28,37,58,35,27,6,3,9,76,80,7,10,60,67,4,19,0]),([aB,X,J,Y,N,B],[33,24,115,116,63,89,29,30,163,37,58,35,27,85,94,48,47,76,13,53,7,70,64,60,67,43,19,0]),([ad,ae,A,X,J,B],[82,84,65,62,156,27,6,96,4,51,45,3,76,50,1,20,129,80,28,79,7]),([O,A,X,N,B,cd],[2,16,109,83,84,82,60,20,18,1,46,54,4,3,6,22,221,201,0]),([aL,X,J,Y,N,B],[33,24,23,21,63,45,29,30,28,37,58,35,27,46,54,48,47,76,13,53,7,70,64,60,67,43,19,0]),([aL,I,J,M,al,N],[52,45,23,21,33,24,28,37,29,30,76,41,5,26,105,91,70,64,49,57,55,56,25,43,19])]
noncomputable def stop_G5x24 : List StP :=[([ad,ae,A,I,J,B],[147,94,65,62,121,120,126,112,4,24,89,11,1,35,58,125,48,114,113,23,21,28,79,95,98,118,119,19,7,13]),([A,cP,J,Y,N,B],[33,24,23,21,142,45,29,30,28,37,58,35,102,27,46,54,48,47,76,77,55,56,49,57,70,64,60,67,43,19]),([O,A,X,al,N,B],[51,45,35,27,1,7,68,33,24,72,103,29,30,8,2,3,9,25,141,99,4,165,22,0])]
noncomputable def stop_D5 : BTree StP :=(BN (BN (BN (BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BL stop_G5x2)) (BN (BL stop_G5x3) (BL stop_G5x4))) (BN (BN (BN (BL stop_G5x5) (BL stop_G5x6)) (BN (BL stop_G5x7) (BL stop_G5x8))) (BN (BN (BL stop_G5x9) (BL stop_G5x10)) (BN (BL stop_G5x11) (BL stop_G5x12))))) (BL stop_G5x13)) (BN (BN (BL stop_G5x14) (BN (BN (BN (BL stop_G5x15) (BL stop_G5x16)) (BL stop_G5x17)) (BN (BL stop_G5x18) (BL stop_G5x19)))) (BN (BL stop_G5x20) (BN (BL stop_G5x21) (BN (BL stop_G5x22) (BN (BL stop_G5x23) (BL stop_G5x24)))))))
set_option maxHeartbeats 0 in
theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x2 : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x3 : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x4 : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x5 : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x6 : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x7 : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x8 : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x9 : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x10 : K true stop_T stop_t 4 stop_D4 stop_G5x10 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x11 : K true stop_T stop_t 4 stop_D4 stop_G5x11 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x12 : K true stop_T stop_t 4 stop_D4 stop_G5x12 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x13 : K true stop_T stop_t 4 stop_D4 stop_G5x13 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x14 : K true stop_T stop_t 4 stop_D4 stop_G5x14 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x15 : K true stop_T stop_t 4 stop_D4 stop_G5x15 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x16 : K true stop_T stop_t 4 stop_D4 stop_G5x16 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x17 : K true stop_T stop_t 4 stop_D4 stop_G5x17 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x18 : K true stop_T stop_t 4 stop_D4 stop_G5x18 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x19 : K true stop_T stop_t 4 stop_D4 stop_G5x19 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x20 : K true stop_T stop_t 4 stop_D4 stop_G5x20 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x21 : K true stop_T stop_t 4 stop_D4 stop_G5x21 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x22 : K true stop_T stop_t 4 stop_D4 stop_G5x22 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x23 : K true stop_T stop_t 4 stop_D4 stop_G5x23 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C5x24 : K true stop_T stop_t 4 stop_D4 stop_G5x24 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LL stop_B stop_W stop_I4 stop_C5x1)) (LL stop_B stop_W stop_I4 stop_C5x2)) (LN (LL stop_B stop_W stop_I4 stop_C5x3) (LL stop_B stop_W stop_I4 stop_C5x4))) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x5) (LL stop_B stop_W stop_I4 stop_C5x6)) (LN (LL stop_B stop_W stop_I4 stop_C5x7) (LL stop_B stop_W stop_I4 stop_C5x8))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x9) (LL stop_B stop_W stop_I4 stop_C5x10)) (LN (LL stop_B stop_W stop_I4 stop_C5x11) (LL stop_B stop_W stop_I4 stop_C5x12))))) (LL stop_B stop_W stop_I4 stop_C5x13)) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x14) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x15) (LL stop_B stop_W stop_I4 stop_C5x16)) (LL stop_B stop_W stop_I4 stop_C5x17)) (LN (LL stop_B stop_W stop_I4 stop_C5x18) (LL stop_B stop_W stop_I4 stop_C5x19)))) (LN (LL stop_B stop_W stop_I4 stop_C5x20) (LN (LL stop_B stop_W stop_I4 stop_C5x21) (LN (LL stop_B stop_W stop_I4 stop_C5x22) (LN (LL stop_B stop_W stop_I4 stop_C5x23) (LL stop_B stop_W stop_I4 stop_C5x24)))))))
noncomputable def stop_G6x0 : List StP :=[([ab,A,I,aG,M,N,B],[115,44,11,13,66,5,6,15,18,59,8,68,3,27,1]),([O,A,X,M,Y,N,B],[21,23,41,61,95,98,1,56,55,57,49,52,39,113,114,63,103,29,30,28,37,3,85,97,105,91,121,120,119,118,141,99,132,139,43,19,217,0]),([O,A,X,N,B],[2,1,16,78,77,9,50,6,10,22,86,20,25,221,201,216,243,0]),([ac,O,A,I,N,B],[5,26,34,9,2,32,6,10,25,22,18,16,77,12,7,31,217,201,278,0]),([O,ab,A,I,M,N,B],[13,66,7,2,44,11,6,15,18,59,8,3,77,10,201,216]),([bJ,O,A,I,M,N,B],[80,8,40,31,26,25,6,111,22,138,21,2,13,103,9,10,4,0])]
noncomputable def stop_G6x1 : List StP :=[([A,cK,I,J,M,N,B],[8,32,12,40,16,17,53,3,5,128,15,10,14,36]),([A,X,J,al,Y,N,B],[33,24,23,21,2,32,16,58,35,3,9,27,25,13,7,1,53,20,6,10,4,60,22,0]),([an,A,X,J,Y,N,B],[2,16,9,25,7,34,1,6,4,58,83,20,84,22,67,201,0]),([A,I,bX,M,Y,N,B],[52,39,23,21,33,24,115,16,61,41,11,3,1,31,12,26,13,53,7,5,25,6,10,22,18,213,206,0]),([cj,A,I,J,M,N,B],[2,32,12,31,73,53,9,5,6,10,4,22,18,8,42,25])]
noncomputable def stop_G6x2 : List StP :=[([O,a0,A,I,M,N,B],[17,66,7,8,12,31,3,10,71,18,59,33,9,2,216]),([A,X,I,aG,M,N,B],[115,16,11,17,110,3,6,75,86,74,68,1,13,5,215,236,0]),([ac,A,I,aG,M,N,B],[115,32,1,17,34,3,6,10,14,36,8,74,11,27,5]),([A,I,J,M,db,N,B],[51,45,23,21,100,89,32,16,76,104,5,12,68,17,53,73,42,74,10,6,36,86]),([O,ba,A,I,M,N,B],[17,34,7,8,12,31,9,25,10,111,4,138,0])]
noncomputable def stop_G6x3 : List StP :=[([O,aK,A,I,M,N,B],[17,34,7,16,40,9,25,15,38,14,36,52,12,2,217]),([O,aD,A,I,M,N,B],[17,66,7,2,40,9,15,6,14,22,12,8,39,3,10,18,265]),([O,A,X,I,Y,N,B],[21,23,35,58,98,95,5,56,55,57,49,33,24,114,113,72,171,29,30,28,37,11,46,54,48,47,120,121,118,119,189,157,173,170,43,19,216,0])]
noncomputable def stop_G6x4 : List StP :=[([O,A,X,I,M,N,B],[21,23,17,110,7,2,16,11,3,6,22,86,10,15,206,201,217,216,0]),([O,ab,A,M,Y,N,B],[61,41,21,23,35,58,1,56,55,57,49,39,52,97,85,91,105,33,24,63,103,29,30,28,37,77,46,54,48,47,141,99,132,139,43,19,201]),([aA,I,J,M,Y,N,B],[52,39,23,21,33,24,2,16,61,41,12,3,1,10,71,14,36,26,13,5,6,255,346,203,0]),([A,I,bZ,M,Y,N,B],[52,39,23,21,33,24,2,16,61,41,11,3,1,31,12,26,13,53,7,5,25,6,10,185,18,213,206,0])]
noncomputable def stop_G6x5 : List StP :=[([O,A,X,Y,N,B],[2,13,16,34,26,9,50,1,6,10,22,86,7,77,25,201,221,0]),([ac,O,A,I,Y,N,B],[58,35,24,33,54,46,47,48,21,23,41,61,5,56,55,57,49,52,39,72,171,29,30,28,37,77,85,97,105,91,189,157,173,170,43,19,201]),([aJ,O,A,I,M,N,B],[44,2,71,6,22,16,41,1,35,5,10,57,49,11,3,12,9,4,19,225,0]),([ao,O,A,I,M,N,B],[17,7,8,2,11,9,123,38,18,30,3,12,4,47,81,0])]
noncomputable def stop_G6x6 : List StP :=[([O,A,X,M,N,B],[2,1,16,66,40,12,50,6,15,22,86,20,3,31,201,217,216,221,243,0]),([ac,O,A,I,M,N,B],[17,34,2,32,3,6,10,14,36,8,11,77,15,201,217]),([aQ,O,A,I,M,N,B],[13,2,16,40,31,26,25,6,4,10,22,7,49,206,0])]
noncomputable def stop_G6x7 : List StP :=[([aT,O,A,I,M,N,B],[17,34,2,12,3,10,6,14,36,11,9,8,24,15,243]),([A,X,J,Y,N,B,aq],[33,24,23,21,100,89,29,30,28,37,8,58,35,83,46,54,48,47,11,134,17,53,7,84,82,60,20,5,43,19,6,119,229,201,0]),([aS,O,A,I,M,N,B],[2,71,6,59,22,21,23,41,1,35,5,10,18,52,39,33,24,11,3,304,243,265,0]),([O,A,I,M,N,B,aP],[21,23,41,61,35,58,56,55,57,49,63,39,72,24,29,30,28,37,8,11,3,31,12,25,9,43,19,6,22,220,223,0])]
noncomputable def stop_G6x8 : List StP :=[([A,I,J,M,af,B,aF],[51,45,23,21,100,89,62,65,4,2,8,76,73,1,5,68,20,53,74,42,6,18,291,210,238,0]),([A,X,J,Y,N,B,aF],[33,93,23,21,51,45,29,30,4,2,8,140,109,83,6,9,48,3,76,53,7,10,1,20,86,18,229,201,0]),([O,bS,A,I,M,N,B],[80,17,8,23,53,7,2,12,40,9,26,111,71,196,36,30,4,0]),([O,A,I,M,N,B,as],[21,23,41,1,109,140,56,55,143,168,13,17,63,39,72,93,29,30,146,37,8,11,9,31,12,15,6,48,4,3,81,18,223,206,0]),([ab,aA,I,J,M,N,B],[2,44,12,13,88,5,6,15,18,14,8,68,3,27,1,36])]
noncomputable def stop_G6x9 : List StP :=[([A,I,aG,M,Y,N,B],[177,39,23,21,175,24,115,16,61,41,11,3,1,31,12,26,13,34,7,5,25,6,10,75,18,290,0]),([A,bv,I,J,Y,N,B],[33,24,114,39,23,21,159,169,29,30,28,37,3,11,26,5,25,13,88,1,31,36,22,42,10,6,19,201,0]),([ad,O,A,I,M,B],[17,6,7,10,8,2,11,40,3,26,15,4,80,14,12,9,92,206,0])]
noncomputable def stop_G6x10 : List StP :=[([O,A,X,I,N,B],[2,5,16,34,26,9,50,6,10,22,86,7,11,25,201,216,217,221,265,0]),([O,ab,A,M,N,B],[40,1,12,66,2,16,77,9,6,15,22,14,20,44,31,25,216,201,279,0]),([co,O,A,I,M,N,B],[17,2,11,6,15,22,14,8,40,13,1,50,3,10,4,223,201,216,0]),([ac,aA,I,J,M,N,B],[2,32,1,17,53,3,6,10,14,36,8,74,12,27,5])]
noncomputable def stop_G6x11 : List StP :=[([ac,bP,A,I,J,N,B],[3,93,128,32,1,26,111,15,22,18,8,122,12,134,34,42,5,73]),([az,A,X,J,Y,N,B],[2,9,26,13,1,10,96,22,136,102,28,18,8,27,25,49,67,4,201,0]),([au,A,X,J,Y,N,B],[8,9,25,50,34,1,78,10,22,6,4,2,37,27,49,67,19,201,0]),([O,A,aM,I,M,N,B],[21,23,17,7,53,2,32,16,12,3,9,15,10,4,11,105,22,81,217]),([A,I,J,M,df,N,B],[52,39,23,21,100,89,8,32,16,61,41,5,26,11,12,31,17,53,7,74,6,10,22,18])]
noncomputable def stop_G6x12 : List StP :=[([bQ,A,I,J,M,N,B],[32,2,16,122,31,80,26,25,96,10,36,75,18,17,213,0]),([A,X,I,J,M,aO,B],[2,8,69,6,10,11,17,50,3,75,42,20,1,7,71,5,19,210,202,0])]
noncomputable def stop_G6x13 : List StP :=[([ab,A,bA,J,M,N,B],[8,122,52,1,40,5,123,10,144,14,78,32,34,73,3,27,4,281]),([A,I,c3,J,M,N,B],[12,31,44,8,69,16,1,13,66,3,5,123,10,59,75,14,205,213,0]),([aE,X,I,J,M,N,B],[2,16,69,12,17,110,9,6,14,4,74,68,1,7,42,270,0]),([aA,X,I,J,M,N,B],[2,16,69,12,17,110,3,6,14,4,74,68,1,7,42,348,255,0]),([A,I,J,bC,Y,N,B],[52,148,23,21,33,24,100,89,29,30,28,37,95,98,12,3,1,10,71,22,36,26,134,5,42,74,19,201,0]),([aW,O,A,I,M,N,B],[7,2,40,12,26,9,38,15,4,8,57,22,13,11,3,223,0])]
noncomputable def stop_G6x14 : List StP :=[([bp,A,X,J,Y,N,B],[8,69,9,13,7,1,20,38,18,10,50,27,25,3,4,47,64,131,201,0]),([ap,A,X,J,Y,N,B],[113,114,12,176,174,20,1,42,121,120,118,33,24,23,21,78,29,30,28,37,58,35,27,46,54,48,47,13,53,7,43,19,0]),([cA,A,I,J,M,N,B],[8,69,12,1,17,53,3,5,42,123,4,36,10,11,20,19,213,214])]
noncomputable def stop_G6x15 : List StP :=[([A,X,bA,J,M,N,B],[52,8,32,1,78,16,11,154,104,3,6,122,18,4,34,73,74,14,5,215,0]),([A,I,c4,J,M,N,B],[51,45,8,2,136,110,5,26,16,28,14,20,122,68,15,6,4,49,270]),([aH,O,A,I,M,N,B],[17,34,2,16,11,9,25,6,4,7,12,10,22,91,81,206,217,0]),([ad,O,A,I,M,Y,B],[130,127,65,62,97,10,15,6,4,21,23,41,61,35,58,87,7,14,52,39,33,24,2,8,12,3,19,213,0]),([cg,O,A,I,M,N,B],[13,2,3,6,10,22,18,8,41,61,26,17,5,11,15,4,223,201,217,0])]
noncomputable def stop_G6x16 : List StP :=[([A,I,J,M,Y,aC,B],[52,148,115,162,33,93,2,29,61,41,12,9,1,11,26,13,80,7,5,3,6,10,4,19,245,202,203,0]),([ad,ab,A,J,M,Y,B],[11,12,65,62,126,112,94,15,6,4,40,23,21,33,24,51,45,28,79,58,35,76,13,7,27,48,125,144,20,1,201,0]),([aB,I,J,M,Y,N,B],[52,39,178,116,33,24,2,16,61,41,11,9,1,31,12,26,13,53,7,5,15,6,18,4,257,347,203,0]),([aL,I,J,M,Y,N,B],[52,39,23,21,33,24,2,16,61,41,11,3,1,31,12,26,13,53,7,5,25,6,10,4,19,277,203,0])]
noncomputable def stop_G6x17 : List StP :=[([ct,A,I,J,M,N,B],[2,16,12,1,7,66,9,25,6,15,4,22,14,20,31]),([O,A,I,aN,M,N,B],[21,23,41,1,13,73,53,63,39,2,44,16,11,12,3,31,9,6,15,4,48,22,19,216]),([an,ad,A,I,J,M,Y],[4,79,28,172,137,87,73,19,81,65,107,97,10,71,22,52,39,80,33,24,2,8,11,3,20,42,244,239,0])]
noncomputable def stop_G6x18 : List StP :=[([A,I,J,M,b0,N,B],[52,39,23,21,33,24,8,2,16,32,154,104,11,3,1,31,12,26,13,34,7,5,25,6,4,22,19,277,214,305,0]),([A,I,J,M,dc,N,B],[52,39,23,21,9,25,32,8,2,16,154,104,11,1,31,12,17,34,7,5,6,10,36,22,18,207,213,0]),([A,I,J,M,Y,af,B],[2,32,8,179,145,31,46,1,6,38,4,75,17,13,5,3,201,0]),([ae,A,I,J,N,B],[2,5,32,26,27,50,66,6,10,25,4,59,129,16,101,96,7,18,219,0]),([A,I,J,bg,Y,N,B],[52,39,23,21,33,24,159,169,29,30,28,37,61,41,11,3,1,31,12,26,187,13,53,7,42,25,10,6,124,4,19,201,0]),([A,I,J,M,Y,bi,B],[52,39,23,21,33,151,2,8,61,41,12,9,1,11,26,13,17,7,74,46,6,10,22,81,205,247,0]),([A,bd,J,M,Y,N,B],[52,39,23,21,33,24,63,108,29,30,28,37,61,41,11,3,20,31,12,26,13,53,7,5,25,10,6,60,4,19,201,0]),([A,bu,J,M,Y,N,B],[52,39,23,21,113,24,63,108,29,30,146,37,61,41,11,3,1,31,12,17,53,20,7,5,25,4,22,10,6,81,201,0]),([aU,ab,A,I,J,N,B],[42,24,33,83,1,35,58,54,46,47,48,100,89,11,134,13,5,74,14,36,142,108,66,29,30,117,82])]
noncomputable def stop_G6x19 : List StP :=[([ae,A,X,J,N,B],[2,1,32,78,3,50,34,6,10,4,36,20,27,129,16,101,96,7,18,219,205,0]),([A,I,J,M,Y,bh,B],[52,148,23,21,33,24,2,8,179,145,12,9,70,85,26,17,13,7,5,3,6,10,22,19,207,246,0]),([A,bx,J,M,Y,N,B],[52,39,23,21,33,93,51,45,29,30,146,37,61,41,11,9,20,31,12,26,76,13,53,7,5,15,6,22,14,201,0]),([bL,A,I,M,Y,N,B],[21,23,41,61,35,58,13,53,7,52,39,33,24,2,16,11,3,20,31,12,42,25,9,6,10,75,18,206,0]),([A,I,J,M,Y,bk,B],[52,39,23,21,33,24,2,8,61,41,12,9,70,11,26,7,13,74,3,6,10,22,19,239,0])]
noncomputable def stop_G6x20 : List StP :=[([ab,ae,A,I,J,N,B],[5,2,44,50,88,6,15,4,59,83,3,1,101,19,219])]
noncomputable def stop_G6x21 : List StP :=[([ae,A,J,M,Y,N,B],[39,52,41,61,3,11,1,31,12,23,21,113,114,2,16,98,95,13,53,7,27,121,120,119,118,6,10,22,18,201,219,0]),([ay,A,I,J,M,Y,B],[30,29,97,85,126,112,94,3,6,10,14,59,52,39,23,21,33,93,2,8,61,41,12,54,1,19,26,13,74,227,202,203,0])]
noncomputable def stop_G6x22 : List StP :=[([ad,ab,A,X,I,J,B],[147,149,65,62,94,3,6,38,4,100,89,134,50,5,42,9,51,45,136,28,79,27,144,81,1,7,213,201]),([ad,A,X,J,M,Y,B],[65,62,97,11,6,71,4,12,23,21,113,114,51,45,28,79,40,3,98,95,76,13,7,5,119,118,144,20,1,0]),([aw,A,I,J,M,Y,B],[30,29,97,11,56,55,54,46,6,10,14,36,52,148,23,21,33,24,2,8,154,104,31,3,64,26,13,5,226,202,203,0]),([aX,A,J,M,Y,N,B],[39,52,41,61,9,11,1,31,12,23,21,26,78,29,30,28,37,13,53,7,27,25,4,67,18,201,0]),([aR,A,I,J,M,Y,B],[30,29,97,85,56,55,54,46,6,10,14,36,52,39,23,21,33,24,2,8,61,41,11,3,64,26,13,74,225,215,203,0]),([ad,ac,ab,A,I,J,B],[3,9,147,149,65,62,156,10,96,4,1,26,100,89,11,134,13,5,42,142,32,2,8,73,191,81,19,0])]
noncomputable def stop_G6x23 : List StP :=[([A,X,J,Y,N,B,as],[33,39,23,21,51,45,29,30,163,37,8,61,41,83,85,94,48,91,3,76,13,88,7,70,64,124,20,1,43,81,6,18,229,201,0]),([A,X,J,Y,N,B,aP],[33,24,23,21,63,108,29,30,28,37,8,58,35,83,46,54,48,47,158,13,53,7,84,82,60,20,4,1,18,6,22,229,201,0]),([ad,A,X,J,Y,B],[8,10,69,96,3,9,13,7,1,20,4,80,102,19,92,50,26,27,131,201,0]),([O,A,I,M,N,B,aq],[21,23,104,20,35,5,56,55,57,49,17,13,63,103,72,24,29,30,28,37,8,12,3,10,15,105,4,11,18,14,223,206,0]),([A,I,J,M,al,N,aP],[52,39,23,21,33,24,28,37,29,30,8,22,61,41,124,26,105,91,85,97,1,49,57,55,56,75,25,5,43,19,165,215,0]),([cm,A,I,J,M,N],[44,14,16,36,1,31,73,66,133,167,15,38,2,13,40,48])]
noncomputable def stop_G6x24 : List StP :=[([au,O,A,I,M,N,B],[17,34,8,12,31,9,25,10,22,7,6,4,2,37,19,206,0]),([cw,A,I,J,M,N],[32,14,2,36,67,188,17,34,5,25,10,71,16,144,26])]
noncomputable def stop_G6x25 : List StP :=[([O,ap,A,I,M,N,B],[17,73,34,32,44,12,3,111,15,14,8,11,4,91,18,0]),([O,A,I,M,al,N,B],[21,23,41,1,35,5,13,7,53,52,39,33,24,8,32,16,11,3,12,31,9,25,6,10,4,22,0]),([O,A,I,M,N,B,cd],[2,16,104,20,109,140,127,130,57,7,14,13,12,3,31,25,47,4,6,22,223,206,0]),([O,A,I,bY,M,N,B],[21,23,41,1,7,35,5,56,55,13,14,49,63,39,8,2,16,12,40,3,31,26,15,6,22,4,0])]
noncomputable def stop_G6x26 : List StP :=[([ab,bN,A,J,M,N,B],[11,148,122,44,40,5,123,10,22,14,8,76,66,20,9,26,1,7]),([A,cM,I,J,M,N,B],[8,44,9,26,16,11,1,40,13,88,10,15,18,59]),([A,I,J,M,dg,N,B],[51,45,23,21,33,24,8,32,16,76,104,1,12,68,58,35,13,88,7,3,9,25,6,10,22,14]),([an,O,A,I,M,N,B],[73,34,2,16,12,31,9,25,6,4,22,206,0]),([aI,O,A,I,M,N,B],[73,66,2,16,12,31,3,6,4,13,9,15,22,47,19,206,216,0])]
noncomputable def stop_G6x27 : List StP :=[([cu,A,I,J,M,N,B],[8,44,11,13,66,9,5,111,15,36,14,24,1,27,280]),([ae,A,I,J,Y,N,B],[24,33,11,3,26,5,25,114,113,23,21,2,16,95,98,27,120,121,118,119,13,53,7,6,10,22,18,201,219,0]),([cC,A,I,J,M,N,B],[8,69,11,1,20,13,88,9,5,111,4,59,15,3,42,81,213,214]),([ab,A,I,J,bg,N,B],[159,169,11,187,13,42,5,15,38,18,59,51,45,136,33,24,20,27])]
noncomputable def stop_G6x28 : List StP :=[([ae,A,I,J,M,N,B],[2,32,11,1,50,88,3,5,6,10,4,59,8,27,13,15,18,219]),([ae,A,X,J,Y,N,B],[2,32,50,53,6,10,4,36,8,22,19,219,0]),([ab,A,I,J,M,bh,B],[2,44,85,7,88,5,6,15,19,59,8,70,3,117,1])]
noncomputable def stop_G6x29 : List StP :=[([ab,A,I,J,M,aC,B],[2,44,11,13,136,5,6,15,18,81,29,102,3,27,1,49,4]),([ae,A,J,M,N,B],[2,1,44,40,50,34,27,6,15,68,4,36,129,16,96,7,101,18,219,0]),([A,X,bw,I,J,M,B],[2,8,15,38,69,12,17,50,9,81,4,5,1,7,19,238,0]),([ad,A,I,J,M,al,Y],[65,107,97,10,71,22,52,39,23,21,33,24,28,79,2,8,61,41,11,3,12,1,26,19,7,13,5,244,239,0]),([ad,ac,ab,A,J,M,B],[82,84,11,12,65,62,126,112,156,27,129,4,51,45,76,17,1,3,20,80,5,28,79,7,0]),([ac,aX,A,J,M,N,B],[20,51,45,76,50,1,3,68,18,59,39,52,66,83,5,97,85,142,169,29,30,13,117,147]),([aw,ab,A,I,J,M,B],[10,71,18,36,2,44,31,13,17,5,81,8,64,3,101])]
noncomputable def stop_G6x30 : List StP :=[([O,az,A,I,M,N,B],[17,34,7,2,12,122,9,128,10,123,22,28,14,8,18,4,0]),([ae,A,J,Y,N,B],[2,9,32,26,50,34,1,6,10,25,4,36,27,129,16,96,7,101,22,18,219,0]),([ac,ab,A,J,Y,N,B],[24,33,35,58,1,54,46,47,48,39,52,41,61,5,97,85,91,105,23,21,142,8,2,16,190,77,55,56,49,57,117,156,180,22,18,219]),([ac,ae,A,J,M,N,B],[1,2,32,50,53,6,10,4,36,83,11,5,101,19,219]),([cf,ab,A,I,J,M,B],[10,71,19,59,2,44,85,13,17,74,8,1,3,27]),([ab,aB,I,J,M,N,B],[2,44,11,13,88,5,6,15,18,59,8,68,9,27,1]),([ay,ab,A,I,J,M,B],[10,71,19,59,2,44,11,13,17,74,8,1,54,101])]
noncomputable def stop_G6x31 : List StP :=[([ck,A,I,J,M,N,B],[44,32,11,1,50,34,3,123,10,4,36,40,5,27,19,281]),([A,X,I,J,bF,N,B],[33,8,44,5,90,16,11,140,109,3,6,128,14,4,76,66,68,38,7,18,215,0]),([ac,A,I,J,bF,N,B],[44,128,33,1,26,5,111,15,14,18,8,90,61,41,11,27,66,7,4,280]),([A,I,cW,J,M,N,B],[51,45,44,2,16,1,20,13,88,9,74,68,7,15,6,59,86]),([ac,A,I,J,M,bi,B],[2,32,1,73,53,46,6,10,14,36,8,74,11,117,5]),([ac,A,bd,J,M,N,B],[63,108,1,158,17,20,3,10,71,14,36,52,39,80,100,89,42,27])]
noncomputable def stop_G6x32 : List StP :=[([A,X,J,Y,af,B],[2,46,8,13,34,69,1,78,10,96,18,75,50,117,3,4,7,20,205,218,201,0]),([ao,A,X,J,Y,N,B],[114,113,9,174,176,42,1,20,120,121,18,52,24,23,21,78,29,30,182,37,58,35,27,46,54,105,47,13,53,7,43,81,0]),([aJ,A,X,J,Y,N,B],[32,2,13,20,38,6,22,16,50,27,25,9,1,7,4,67,19,201,0]),([aU,A,I,J,Y,N,B],[24,33,12,3,26,5,25,40,23,21,90,29,30,28,37,27,31,13,53,7,4,133,18,201,0])]
noncomputable def stop_G6x33 : List StP :=[([ad,ac,A,X,J,M,B],[82,84,65,62,97,11,6,71,4,51,45,76,50,1,20,12,80,100,89,28,79,27,7,150,19,5,213,201]),([ad,A,X,I,J,Y,B],[65,62,94,3,6,38,4,9,114,113,23,21,100,89,28,79,11,26,95,98,1,118,119,134,13,7,150,42,19,0]),([aw,A,X,I,J,M,B],[30,29,6,38,15,14,36,2,8,69,31,17,50,3,4,5,64,13,226,214,0]),([aB,X,I,J,M,N,B],[2,16,69,11,17,110,9,6,59,86,74,68,1,13,42,349,257,0]),([ad,ac,A,I,J,Y,B],[3,9,65,62,97,10,96,4,26,52,39,23,21,100,89,28,79,61,41,27,137,172,134,13,7,150,42,19,201,0]),([ce,ac,A,I,J,M,B],[15,38,14,36,2,32,64,17,13,46,8,5,11,27]),([aw,ac,A,I,J,M,B],[15,38,14,36,2,32,64,17,13,3,8,5,31,101])]
noncomputable def stop_G6x34 : List StP :=[([A,X,I,J,M,aC,B],[2,29,69,11,17,110,3,6,14,4,135,102,1,7,42,214,231,0]),([ac,A,I,J,M,aC,B],[2,32,1,17,80,3,6,10,14,92,29,135,11,27,49,5,4]),([bn,A,X,I,J,M,B],[65,62,82,84,126,112,147,149,22,2,8,69,11,17,50,3,81,4,5,1,7,19,237,0]),([bo,A,X,I,J,M,B],[30,29,6,38,15,14,4,2,8,69,31,73,50,54,5,1,13,19,237,238,0]),([ba,A,X,J,Y,N,B],[8,9,26,13,34,102,10,111,18,36,51,1,2,27,25,64,22,0]),([aS,A,X,J,Y,N,B],[2,13,102,10,96,18,75,33,24,80,1,8,45,50,27,25,9,201,0]),([ay,A,X,I,J,M,B],[30,29,6,38,15,14,59,2,8,69,11,17,50,54,4,74,1,13,19,227,214,0]),([an,aJ,A,I,J,M,N],[37,28,91,1,57,49,47,5,19,43,44,2,20,185,197,42,165,123,96,16,61,41,133,26,10,0]),([ac,aB,I,J,M,N,B],[2,32,1,17,53,9,6,10,14,18,8,74,11,27,59,5]),([ay,ac,A,I,J,M,B],[15,38,14,59,2,32,1,17,13,54,19,8,74,11,101])]
noncomputable def stop_D6 : BTree StP :=(BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BN (BL stop_G6x3) (BL stop_G6x4)))) (BN (BN (BN (BL stop_G6x5) (BL stop_G6x6)) (BN (BL stop_G6x7) (BL stop_G6x8))) (BN (BL stop_G6x9) (BL stop_G6x10)))) (BN (BN (BL stop_G6x11) (BL stop_G6x12)) (BN (BL stop_G6x13) (BN (BL stop_G6x14) (BL stop_G6x15))))) (BN (BN (BN (BN (BN (BL stop_G6x16) (BL stop_G6x17)) (BN (BL stop_G6x18) (BL stop_G6x19))) (BN (BL stop_G6x20) (BN (BL stop_G6x21) (BL stop_G6x22)))) (BN (BL stop_G6x23) (BL stop_G6x24))) (BN (BN (BL stop_G6x25) (BL stop_G6x26)) (BN (BN (BN (BL stop_G6x27) (BL stop_G6x28)) (BN (BL stop_G6x29) (BL stop_G6x30))) (BN (BN (BL stop_G6x31) (BL stop_G6x32)) (BN (BL stop_G6x33) (BL stop_G6x34)))))))
set_option maxHeartbeats 0 in
theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x6 : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x7 : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x8 : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x9 : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x10 : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x11 : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x12 : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x13 : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x14 : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x15 : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x16 : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x17 : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x18 : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x19 : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x20 : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x21 : K true stop_T stop_t 5 stop_D5 stop_G6x21 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x22 : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x23 : K true stop_T stop_t 5 stop_D5 stop_G6x23 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x24 : K true stop_T stop_t 5 stop_D5 stop_G6x24 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x25 : K true stop_T stop_t 5 stop_D5 stop_G6x25 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x26 : K true stop_T stop_t 5 stop_D5 stop_G6x26 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x27 : K true stop_T stop_t 5 stop_D5 stop_G6x27 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x28 : K true stop_T stop_t 5 stop_D5 stop_G6x28 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x29 : K true stop_T stop_t 5 stop_D5 stop_G6x29 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x30 : K true stop_T stop_t 5 stop_D5 stop_G6x30 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x31 : K true stop_T stop_t 5 stop_D5 stop_G6x31 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x32 : K true stop_T stop_t 5 stop_D5 stop_G6x32 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x33 : K true stop_T stop_t 5 stop_D5 stop_G6x33 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C6x34 : K true stop_T stop_t 5 stop_D5 stop_G6x34 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LN (LL stop_B stop_W stop_I5 stop_C6x3) (LL stop_B stop_W stop_I5 stop_C6x4)))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x5) (LL stop_B stop_W stop_I5 stop_C6x6)) (LN (LL stop_B stop_W stop_I5 stop_C6x7) (LL stop_B stop_W stop_I5 stop_C6x8))) (LN (LL stop_B stop_W stop_I5 stop_C6x9) (LL stop_B stop_W stop_I5 stop_C6x10)))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x11) (LL stop_B stop_W stop_I5 stop_C6x12)) (LN (LL stop_B stop_W stop_I5 stop_C6x13) (LN (LL stop_B stop_W stop_I5 stop_C6x14) (LL stop_B stop_W stop_I5 stop_C6x15))))) (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x16) (LL stop_B stop_W stop_I5 stop_C6x17)) (LN (LL stop_B stop_W stop_I5 stop_C6x18) (LL stop_B stop_W stop_I5 stop_C6x19))) (LN (LL stop_B stop_W stop_I5 stop_C6x20) (LN (LL stop_B stop_W stop_I5 stop_C6x21) (LL stop_B stop_W stop_I5 stop_C6x22)))) (LN (LL stop_B stop_W stop_I5 stop_C6x23) (LL stop_B stop_W stop_I5 stop_C6x24))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x25) (LL stop_B stop_W stop_I5 stop_C6x26)) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x27) (LL stop_B stop_W stop_I5 stop_C6x28)) (LN (LL stop_B stop_W stop_I5 stop_C6x29) (LL stop_B stop_W stop_I5 stop_C6x30))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x31) (LL stop_B stop_W stop_I5 stop_C6x32)) (LN (LL stop_B stop_W stop_I5 stop_C6x33) (LL stop_B stop_W stop_I5 stop_C6x34)))))))
noncomputable def stop_G7x0 : List StP :=[([au,ab,A,I,J,M,N,B],[8,1,78,13,66,9,25,10,22,2,44,11,5,123,4,14,37,27,49,203,242,211,0]),([O,A,I,M,Y,N,B],[2,17,16,34,40,12,26,9,6,10,22,86,7,31,15,25,206,223,0]),([ac,A,I,J,aN,M,N,B],[2,32,1,17,53,3,6,10,75,18,44,11,12,74,27,73,42,15,4,124,0])]
noncomputable def stop_G7x1 : List StP :=[([A,I,aG,M,N,B],[1,115,122,16,17,34,5,26,15,38,14,36,68,7,25,337,290,236,202,0]),([az,A,X,I,J,M,N,B],[2,1,13,5,10,71,22,8,45,66,89,28,18,11,50,3,4,14,49,204,205,207,210,208,215,236,0]),([au,A,X,I,J,M,N,B],[8,1,78,13,66,5,90,10,22,2,62,18,37,11,50,3,4,14,49,203,242,210,204,215,0]),([au,ac,A,I,J,M,N,B],[8,12,31,50,34,5,90,15,22,2,32,1,3,111,4,18,37,73,27,203,242,212,0]),([A,I,J,M,dh,N,B],[12,2,40,32,17,34,5,26,16,15,38,18,75,1,7,25,4,6,204,208,205,275,202,206,212])]
noncomputable def stop_G7x2 : List StP :=[([O,A,I,M,N,B],[2,17,16,34,40,12,26,9,6,10,22,86,7,31,15,25,223,206,0])]
noncomputable def stop_G7x3 : List StP :=[([A,X,I,J,M,N,B,aF],[2,16,69,12,17,110,9,6,4,74,68,20,7,42,86,18,232,237,205,238,0]),([A,X,I,J,M,N,B,aq],[2,16,69,12,17,110,3,6,36,86,74,20,84,60,1,13,42,14,232,215,226,210,0]),([A,I,J,aN,M,Y,N,B],[52,39,23,21,2,44,16,61,41,11,12,3,1,31,17,73,53,9,6,15,4,5,48,22,18,205,252,0]),([aI,A,I,J,M,Y,N,B],[2,16,12,31,80,88,3,6,4,9,1,7,42,15,22,47,18,206,205,247,0]),([an,A,I,J,M,Y,N,B],[2,16,12,31,7,66,9,25,6,4,20,42,10,22,244,239,203,0]),([ac,A,I,J,M,N,B,aq],[2,32,20,17,53,3,6,10,4,36,8,74,12,83,105,11,42,19,14,233,212,0])]
noncomputable def stop_G7x4 : List StP :=[([bp,A,X,I,J,M,N,B],[8,69,1,20,13,73,5,42,38,18,15,11,50,3,4,131,237,215,238,205,0]),([ap,A,X,I,J,M,N,B],[32,2,20,17,73,135,42,38,15,14,8,11,50,3,36,86,1,67,13,215,248,0]),([ab,A,I,J,M,N,B,aq],[2,44,12,13,88,5,6,15,18,8,20,9,83,84,60,1,36,47,14,203,202,234,205,211,0]),([aA,I,J,M,N,B],[1,2,40,32,17,34,5,26,16,15,38,14,36,68,7,25,204,255,203,0]),([A,bv,I,J,M,N,B],[2,16,1,31,73,66,69,42,15,38,18,75,3,4,13,20,204,208,341,210,261,287,212,331,202,215,205,0])]
noncomputable def stop_G7x5 : List StP :=[([ac,az,A,I,J,M,N,B],[8,1,136,53,3,15,111,14,18,2,12,122,5,22,89,28,27,49,4,204,207,208,212,0]),([ac,A,I,J,M,N,B,dj],[2,32,20,17,53,9,6,10,18,8,74,11,27,12,36,42,4,207,320,0]),([ac,A,I,J,M,da,N,B],[2,32,1,17,53,3,6,10,18,8,74,11,27,12,73,42,4,36,318,202,207]),([aI,ac,A,I,J,M,N,B],[2,16,12,31,73,66,5,6,4,32,1,13,9,10,22,18,42,83,149,133,212,0])]
noncomputable def stop_G7x6 : List StP :=[([bP,A,I,J,M,N,B],[2,16,1,31,13,66,3,10,15,18,14,32,128,96,75,40,26,7,297,254,263,322,205,207,301,227,327,339,202,0]),([az,A,I,J,M,Y,N,B],[2,12,40,13,9,26,10,71,22,136,8,28,14,1,18,49,5,6,4,206,204,208,236,202,203,0]),([ab,az,A,I,J,M,N,B],[8,11,80,88,5,10,123,18,14,2,1,9,128,22,45,28,27,49,4,204,205,208,211,0]),([au,A,I,J,M,Y,N,B],[8,12,31,13,66,9,25,10,22,2,32,6,4,37,1,49,5,19,203,242,206,245,0]),([A,I,J,M,Y,N,B,aq],[52,148,23,21,33,24,2,16,154,104,12,3,20,10,71,105,4,11,26,7,17,5,6,19,14,222,226,202,203,206,0]),([A,I,J,M,al,Y,N,B],[52,39,23,21,33,24,2,32,16,61,41,11,3,12,1,31,26,13,7,53,5,25,6,10,4,22,244,239,202,0])]
noncomputable def stop_G7x7 : List StP :=[([A,I,bA,J,M,N,B],[52,122,8,2,17,34,32,5,26,15,38,16,14,36,1,40,7,25,336,204,298,202,205,0]),([ap,A,I,J,M,Y,N,B],[8,69,12,17,73,3,38,15,14,13,11,1,4,91,5,18,6,264,225,220,261,248,202,203,0]),([ac,ap,A,I,J,M,N,B],[8,32,1,17,53,3,6,10,4,36,2,12,73,74,42,14,11,27,91,19,0]),([ab,ap,A,I,J,M,N,B],[8,44,11,13,73,5,38,15,36,20,9,14,3,1,27,67,19,264,258,287,220,203,202,205,0]),([A,I,J,bC,M,N,B],[1,2,40,32,17,34,16,5,90,15,38,18,75,68,73,3,4,204,208,210,275,212,264,205,311,237,241,203,0]),([A,I,cT,J,M,N,B],[2,11,32,73,34,42,26,16,15,38,18,75,1,31,25,4,209,261,205,206,212])]
noncomputable def stop_G7x8 : List StP :=[([ab,A,X,I,J,N,B],[2,5,44,90,13,66,10,71,18,59,42,9,26,16,1,78,27,50,25,4,20,7,211,210,205,201,303,230,0]),([cr,A,I,J,M,N,B],[2,16,1,31,13,66,3,10,71,18,59,69,9,26,20,7,204,208,272,206,211,285,274,202,205,207])]
noncomputable def stop_G7x9 : List StP :=[([A,I,J,M,c9,N,B],[1,44,40,16,17,34,32,135,15,38,14,36,68,7,3,90,233,224,313,228,209]),([a0,A,I,J,M,Y,N,B],[8,12,40,13,66,3,10,71,14,59,33,9,2,32,1,18,5,6,22,233,205,268,0]),([aT,A,I,J,M,Y,N,B],[2,12,13,34,3,10,6,14,36,40,9,8,24,1,17,5,15,22,218,250,228,204,282,0]),([ba,A,I,J,M,Y,N,B],[8,12,40,13,66,9,25,10,123,14,36,2,1,5,6,22,310,222,204,309,0]),([aS,A,I,J,M,Y,N,B],[2,17,15,96,14,75,52,39,80,33,24,8,31,3,1,12,5,218,206,224,204,222,228,0]),([ab,A,I,cV,J,M,N,B],[2,44,11,13,88,5,6,15,14,8,68,20,3,27,7,9,4,59,328,202,205])]
noncomputable def stop_G7x10 : List StP :=[([aK,A,I,J,M,Y,N,B],[16,40,17,34,9,25,15,38,14,36,52,12,2,44,1,5,6,22,234,207,267,0]),([aD,A,I,J,M,Y,N,B],[2,40,17,66,9,15,6,14,75,12,8,39,26,13,1,10,18,5,224,240,228,204,0]),([ao,A,I,J,M,Y,N,B],[44,32,11,13,7,9,71,10,18,2,8,40,3,1,17,5,4,47,6,81,259,225,220,260,241,202,203,0]),([aJ,A,I,J,M,Y,N,B],[44,2,17,71,6,22,16,7,31,3,1,12,5,9,4,19,206,225,220,202,0]),([ac,ab,A,I,J,N,B],[2,9,32,26,1,50,34,6,10,25,4,36,5,44,90,11,73,71,14,42,27,129,16,101,207,230,0]),([A,I,J,M,c8,N,B],[20,2,40,32,17,34,3,16,15,38,14,75,31,4,7,5,25,209,207,206,211,260])]
noncomputable def stop_G7x11 : List StP :=[([A,I,J,M,dd,N,B],[1,2,40,16,17,34,44,3,15,38,14,36,68,26,7,5,25,6,18,222,207,211,292,202,203,209]),([A,I,J,M,bF,N,B],[1,44,40,16,17,34,33,128,2,15,38,14,59,68,18,26,7,3,10,338,204,207,213,299,202,0]),([A,X,I,J,M,Y,N,B],[2,16,69,11,17,110,3,6,75,86,1,10,13,5,15,206,207,205,210,0]),([A,X,J,M,Y,N,B],[12,2,40,16,13,66,69,1,78,10,71,18,59,50,3,31,4,7,5,6,22,20,205,229,218,201,207,0]),([ac,A,I,J,M,Y,N,B],[2,32,17,53,6,10,14,36,8,15,22,201,207,230,0]),([A,I,J,M,di,N,B],[1,2,40,32,17,34,9,26,16,15,38,14,75,68,4,7,3,6,204,208,207,206,211,273,202]),([aH,ap,A,I,J,M,N],[32,18,16,36,1,17,34,5,25,4,10,14,2,75,20,73,42,71,67,198,195,26,203,202,0]),([A,I,J,M,bg,N,B],[1,2,40,32,17,34,42,16,15,38,14,36,68,7,3,340,204,210,225,212,258,288,220,202,0])]
noncomputable def stop_G7x12 : List StP :=[([ab,A,I,J,M,Y,N,B],[2,44,13,88,6,15,18,59,8,10,22,201,205,211,230,0]),([ab,A,J,M,Y,N,B],[2,12,44,40,13,66,10,71,31,18,59,9,26,1,78,16,7,27,25,6,22,20,205,201,279,0]),([ad,A,I,J,M,Y,B],[8,15,69,38,11,12,17,7,3,9,6,4,80,14,92,40,1,26,5,214,231,206,249,235,211,212,202,0]),([ci,A,I,J,M,N,B],[2,32,1,17,34,5,25,15,38,14,36,12,40,16,7,42,204,208,202,213,276,272,206,212,284,205])]
noncomputable def stop_G7x13 : List StP :=[([A,X,I,J,M,N,B,as],[2,16,69,11,17,110,9,6,59,86,42,68,20,13,149,124,5,18,232,215,227,210,0]),([ac,A,I,J,M,N,B,as],[2,32,1,17,53,9,6,10,14,8,42,12,83,4,7,149,124,5,18,203,202,233,207,212,0]),([ab,A,aM,I,J,M,N,B],[2,44,11,13,88,5,6,15,75,14,32,20,7,3,9,10,4,1,27,60,0]),([aH,ab,A,I,J,M,N,B],[2,16,1,7,34,26,25,6,4,44,12,17,5,15,22,14,20,83,84,67,211,0]),([aw,A,I,J,M,B],[16,15,69,38,64,40,17,80,5,26,14,36,7,214,213,209,226,0]),([ay,A,I,J,M,B],[16,15,69,38,1,40,88,136,74,26,14,59,7,19,214,213,209,227,0])]
noncomputable def stop_G7x14 : List StP :=[([ab,A,I,J,M,N,B,as],[2,44,11,13,88,42,6,15,4,59,8,68,9,83,20,48,3,81,18,234,211,0]),([A,cS,I,J,M,N,B],[2,32,11,17,34,5,26,16,15,38,14,36,1,31,7,74,204,208,209,213,285,269,206,212,274,205])]
noncomputable def stop_G7x15 : List StP :=[]
noncomputable def stop_G7x16 : List StP :=[([bN,A,I,J,M,N,B],[2,16,1,17,34,5,25,15,10,14,18,122,44,96,75,40,26,7,294,253,262,321,204,300,205,207,226,324,202,0]),([A,I,J,M,Y,N,B,as],[52,39,23,21,33,93,2,16,61,41,11,9,1,31,12,26,13,88,7,42,15,6,48,4,3,81,18,222,227,202,203,206,0]),([A,I,J,M,Y,N,B,aP],[52,39,23,21,33,24,2,16,61,41,11,3,20,31,12,26,13,53,7,42,25,6,10,4,19,22,222,225,203,220,0]),([ab,A,I,J,M,N,B,dk],[2,44,12,13,88,42,6,15,14,8,68,3,27,20,59,9,4,205,330,0])]
noncomputable def stop_G7x17 : List StP :=[([A,aM,I,J,M,Y,N,B],[2,32,16,12,17,7,3,9,71,10,4,11,1,105,22,5,6,14,207,251,0]),([A,aM,I,J,M,N,aq],[18,2,36,32,60,188,17,34,5,26,16,15,38,14,75,20,7,4,144,1,25,203,202,0]),([A,I,J,c7,M,N,B],[1,2,40,32,17,34,44,3,15,38,16,14,36,68,7,5,25,204,208,209,269,206,276,211,205,207,284])]
noncomputable def stop_G7x18 : List StP :=[([cG,A,I,J,M,N,B],[2,44,1,12,13,66,5,10,71,18,59,78,32,3,26,7,25,240,254,263,329,286,206,326,293,204,202,203,234,205,207,209]),([aD,ab,A,I,J,M,N,B],[2,78,13,66,9,10,71,18,59,8,12,5,1,45,3,27,240,308,228,306,224,204]),([ac,ab,A,I,J,M,N,B],[2,32,1,50,53,3,6,10,4,36,44,11,17,5,15,14,205,0]),([ao,ab,A,I,J,M,N,B],[8,69,1,20,13,7,9,71,10,18,44,11,17,5,4,14,3,27,47,0]),([aX,A,I,J,M,N,B],[8,69,11,13,66,9,42,10,71,18,59,1,78,26,16,7,25,204,208,203,213,258,211,288,220,210,0])]
noncomputable def stop_G7x19 : List StP :=[([ab,aK,A,I,J,M,N,B],[2,44,12,13,66,5,6,15,18,59,16,78,34,9,3,38,36,51,1,27,222]),([A,I,cZ,J,M,N,B],[1,2,78,16,17,34,32,135,15,38,14,36,12,3,7,90,266,254,271,263,232,212,314,224,240,203,202,209]),([ac,ab,A,J,M,N,B],[2,1,32,78,50,34,3,6,10,4,36,20,12,44,40,73,5,71,31,14,27,129,16,101,205,230,0]),([ad,ab,A,I,J,M,B],[10,71,8,44,1,20,13,73,3,9,4,11,5,19,81,102,80,2,27,26,214,231,211,249,235,206,210,202,0]),([A,I,J,aN,M,N,as],[1,2,40,32,17,34,14,59,44,124,167,15,38,16,18,75,4,68,73,9,48,3,203,202,0])]
noncomputable def stop_G7x20 : List StP :=[([A,X,I,J,M,af,B],[2,8,1,78,17,34,69,5,90,15,38,14,36,31,50,46,4,20,7,42,205,291,218,207,210,215,0]),([ao,A,X,I,J,M,N,B],[44,32,1,20,13,7,42,71,10,18,8,11,50,3,59,86,17,5,133,215,241,0]),([ac,ao,A,I,J,M,N,B],[44,32,1,17,7,3,71,10,14,12,42,18,8,5,27,4,133,259,256,283,220,203,202,207,0]),([aU,A,I,J,M,N,B],[44,32,12,20,17,34,3,15,38,14,36,40,16,5,90,31,7,204,208,212,289,220,210,256,203,0]),([A,I,J,M,bh,B],[20,2,40,32,17,80,5,26,8,15,38,14,92,70,75,7,3,209,246,207,214,0]),([A,bx,I,J,M,N,B],[2,32,1,78,17,34,5,26,16,15,38,14,75,11,7,4,74,204,208,203,213,312,210,273,259,211,207,0])]
noncomputable def stop_G7x21 : List StP :=[([cE,A,I,J,M,N,B],[2,32,1,17,34,5,9,15,38,14,36,11,90,44,40,31,7,250,253,262,319,204,296,286,206,323,202,203,233,205,209]),([A,cR,I,J,M,N,B],[2,16,102,17,34,44,5,90,15,38,14,36,1,7,9,10,18,78,266,253,271,262,232,204,317,211,202,203,218,209]),([ac,A,X,J,M,N,B],[2,1,32,78,17,34,15,38,14,36,20,12,40,16,5,90,50,27,31,4,7,42,212,210,302,207,201,230,0]),([A,I,J,M,af,B],[1,2,31,32,17,34,5,46,8,15,38,14,36,20,7,42,333,210,207,205,215,0]),([A,X,I,J,Y,N,B],[9,2,26,16,17,34,69,5,90,15,38,14,36,11,50,25,4,1,7,6,22,42,207,229,224,201,205,0]),([A,X,J,Y,N,B],[9,2,26,16,13,34,69,1,78,10,96,18,75,50,27,25,4,7,20,205,229,218,201,0]),([ac,A,I,J,Y,N,B],[2,9,32,26,17,34,15,38,25,14,36,12,40,5,90,16,27,31,7,6,22,42,207,201,278,0]),([A,I,J,M,bi,B],[1,2,40,32,73,34,42,26,8,15,38,14,36,11,46,209,247,205,214,0]),([A,I,bd,J,M,N,B],[20,44,16,17,34,5,2,26,15,38,14,36,1,7,25,343,204,220,202,289,210,225,256,211,0]),([A,bu,I,J,M,N,B],[2,16,20,17,34,69,5,25,15,38,14,75,1,4,7,42,204,208,344,202,213,332,210,260,283,211,215,207,0])]
noncomputable def stop_G7x22 : List StP :=[([ac,a0,A,I,J,M,N,B],[2,32,1,17,34,9,6,10,14,36,8,12,11,66,135,71,59,100,5,27,222]),([A,I,J,M,aC,B],[1,2,40,32,17,80,5,26,29,15,38,14,92,102,7,3,4,235,245,214,203,0]),([aH,A,I,J,M,Y,N,B],[2,16,11,136,53,9,25,6,4,12,20,10,75,91,14,5,206,207,246,0]),([aB,I,J,M,N,B],[1,2,40,32,17,66,5,26,16,15,38,14,59,7,68,18,74,204,257,203,0]),([aI,ao,A,I,J,M,N],[44,14,16,59,1,31,4,73,66,3,15,18,2,75,20,7,9,38,133,192,40,200,203,202,0])]
noncomputable def stop_G7x23 : List StP :=[([A,I,c5,J,M,N,B],[2,11,32,17,34,5,26,16,15,38,14,36,1,40,31,7,25,222,240,204,205,295,212,202,203,209]),([A,I,cU,J,M,N,B],[44,102,16,17,34,5,32,26,15,38,14,36,1,78,7,25,234,228,204,316,218,209]),([aT,ac,A,I,J,M,N,B],[2,12,50,34,135,15,38,14,36,8,1,9,40,5,89,27,250,307,228,325,218,204]),([ad,A,X,I,J,M,B],[8,15,69,38,1,20,17,7,5,42,4,102,80,135,14,92,11,50,3,131,214,231,210,249,235,212,211,202,0]),([ad,ac,A,I,J,M,B],[15,38,8,32,11,12,17,7,5,42,4,1,3,14,92,2,80,135,40,27,214,231,212,249,235,210,206,202,0])]
noncomputable def stop_D7 : BTree StP :=(BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BN (BL stop_G7x2) (BL stop_G7x3)) (BL stop_G7x4))) (BN (BN (BL stop_G7x5) (BL stop_G7x6)) (BL stop_G7x7))) (BN (BN (BN (BN (BN (BL stop_G7x8) (BL stop_G7x9)) (BN (BL stop_G7x10) (BL stop_G7x11))) (BL stop_G7x12)) (BN (BL stop_G7x13) (BL stop_G7x14))) (BN (BN (BL stop_G7x15) (BN (BL stop_G7x16) (BL stop_G7x17))) (BN (BN (BL stop_G7x18) (BL stop_G7x19)) (BN (BN (BL stop_G7x20) (BL stop_G7x21)) (BN (BL stop_G7x22) (BL stop_G7x23)))))))
set_option maxHeartbeats 0 in
theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x12 : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x13 : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x14 : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x15 : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x16 : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x17 : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x18 : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x19 : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x20 : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x21 : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x22 : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C7x23 : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3)) (LL stop_B stop_W stop_I6 stop_C7x4))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x5) (LL stop_B stop_W stop_I6 stop_C7x6)) (LL stop_B stop_W stop_I6 stop_C7x7))) (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x8) (LL stop_B stop_W stop_I6 stop_C7x9)) (LN (LL stop_B stop_W stop_I6 stop_C7x10) (LL stop_B stop_W stop_I6 stop_C7x11))) (LL stop_B stop_W stop_I6 stop_C7x12)) (LN (LL stop_B stop_W stop_I6 stop_C7x13) (LL stop_B stop_W stop_I6 stop_C7x14))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x15) (LN (LL stop_B stop_W stop_I6 stop_C7x16) (LL stop_B stop_W stop_I6 stop_C7x17))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x18) (LL stop_B stop_W stop_I6 stop_C7x19)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x20) (LL stop_B stop_W stop_I6 stop_C7x21)) (LN (LL stop_B stop_W stop_I6 stop_C7x22) (LL stop_B stop_W stop_I6 stop_C7x23)))))))
noncomputable def stop_G8x0 : List StP :=[([az,A,I,J,M,N,B],[2,1,40,17,5,26,15,38,22,8,34,16,28,14,68,18,7,25,4,208,203,204,236,202,0]),([au,A,I,J,M,N,B],[8,1,31,17,34,5,25,15,22,2,32,44,38,14,37,40,18,26,7,4,208,203,242,213,245,0]),([A,I,J,M,N,B,aq],[20,2,40,32,17,34,5,26,16,15,38,18,36,60,1,7,25,4,14,209,208,226,248,0]),([ap,A,I,J,M,N,B],[8,69,20,17,73,5,42,10,71,14,1,31,34,26,16,18,36,91,25,4,202,208,204,226,248,209,342,0]),([A,I,J,aN,M,N,B],[1,2,40,32,17,34,44,5,25,15,38,16,18,75,68,73,9,4,124,209,335,252,202,205,0]),([aI,A,I,J,M,N,B],[2,16,1,31,73,66,3,15,4,69,42,26,38,18,75,13,40,47,203,208,204,247,252,209,205,0])]
noncomputable def stop_G8x1 : List StP :=[([A,I,J,M,Y,N,B],[12,2,40,32,17,34,9,26,16,15,38,14,36,1,31,7,5,25,6,22,222,206,204,211,212,202,203,0]),([A,aM,I,J,M,N,B],[2,32,1,31,17,34,5,26,16,15,38,14,75,20,7,4,60,25,202,208,204,209,334,251,207,0]),([aH,A,I,J,M,N,B],[2,16,1,17,34,5,25,15,4,20,40,69,38,14,75,91,26,7,203,208,204,251,246,209,207,0]),([A,I,J,M,N,B,as],[1,2,40,32,17,34,42,26,16,15,38,14,59,68,4,7,124,3,18,209,208,227,241,0]),([ad,A,I,J,M,B],[8,15,69,38,1,40,17,7,5,26,4,80,14,92,214,235,231,213,209,202,0])]
noncomputable def stop_G8x2 : List StP :=[]
noncomputable def stop_G8x3 : List StP :=[([ab,A,I,J,M,N,B],[2,44,11,13,66,5,10,71,18,59,1,78,16,9,26,27,20,7,25,205,204,234,218,206,211,210,202,203,0])]
noncomputable def stop_G8x4 : List StP :=[([aK,A,I,J,M,N,B],[16,40,17,34,5,26,15,38,14,36,51,1,2,44,12,68,7,25,208,204,267,203,202,207,209,0]),([aD,A,I,J,M,N,B],[2,78,17,66,5,90,15,96,14,75,1,8,45,32,16,7,26,12,10,68,18,208,204,315,203,202,224,209,0]),([A,X,I,J,M,N,B],[2,16,1,78,17,34,69,5,90,15,38,14,36,11,50,3,4,20,7,42,205,204,232,218,207,224,210,212,211,202,203,0]),([ac,A,I,J,M,N,B],[2,32,1,17,34,3,15,38,14,36,12,40,5,90,16,27,31,7,42,207,204,233,224,210,212,206,202,203,0]),([ao,A,I,J,M,N,B],[44,32,1,20,17,7,9,15,38,18,40,16,34,5,25,14,59,68,4,47,202,208,204,241,227,209,345,0])]
noncomputable def stop_G8x5 : List StP :=[([a0,A,I,J,M,N,B],[8,1,40,17,66,3,15,71,14,59,2,32,100,5,7,9,10,68,18,74,208,204,268,203,202,205,209,0]),([aT,A,I,J,M,N,B],[2,1,78,17,34,3,15,38,14,36,44,16,5,24,40,9,7,74,208,204,282,203,202,218,209,0])]
noncomputable def stop_D8 : BTree StP :=(BN (BL stop_G8x0) (BN (BL stop_G8x1) (BN (BL stop_G8x2) (BN (BL stop_G8x3) (BN (BL stop_G8x4) (BL stop_G8x5))))))
set_option maxHeartbeats 0 in
theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
set_option maxHeartbeats 0 in
theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LN (LL stop_B stop_W stop_I7 stop_C8x1) (LN (LL stop_B stop_W stop_I7 stop_C8x2) (LN (LL stop_B stop_W stop_I7 stop_C8x3) (LN (LL stop_B stop_W stop_I7 stop_C8x4) (LL stop_B stop_W stop_I7 stop_C8x5))))))
noncomputable def stop_G9x0 : List StP :=[([A,I,J,M,N,B],[1,2,40,32,17,34,5,26,16,15,38,14,36,68,7,25,208,213,0])]
noncomputable def stop_D9 : BTree StP :=(BL stop_G9x0)
set_option maxHeartbeats 0 in
theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 47 (rfl)
def target (x : Fin 6 → Bool) : Bool := (18446704843360041203 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 340281643248721122716403888767775275251
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : neg graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨2, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨2, by omega⟩ ⟨6, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨6, by omega⟩ ⟨39, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨2, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨6, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨39, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 10) :
    ∀ k, k < 10 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 12 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
def tableWitness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 target 12 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_130259__k12

theorem PEqualNP.Outside.V_meta_130259__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446704843360041203 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446704843360041203 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130259__k12.Main.upper, PEqualNP.Outside.V_meta_130259__k12.Main.lower⟩
