import OMAStatements.S_mo_460734
open OMA.S_mo_460734 renaming tensorMap → Qa,invLimProj → Qb,invLimMod → Qc,RModHom → Qd,tensorLimCmp → Qe,modTensor → Qf,CommRing → Qg,CoalgInvSys → Qh,DegreewiseStabilization → Qi,leftCounitAction → Qj,LimCoalgStruct → Qk,rightCounitAction → Ql,RMod → Qm,invLimComulRaw → Qn,GradedCoalgHom → Qo,GradedCoalg → Qp
open Bool renaming xor_assoc → aF,false_xor → aK,and_xor_distrib_left → aL,and_xor_distrib_right → aM,xor_comm → aS,xor_self → aT,and_assoc → aU,true_and → aV
open Eq renaming trans → aH
open Fin renaming castSucc → aN
open List renaming foldr_cons → aC,map_cons → aE,nodup_cons → aO,mem_cons_self → aP,map_map → aQ,eq_nil_of_length_eq_zero → aY,length_map → aZ,range → bA
open Nat renaming le_max_left → aI,le_max_right → aJ,le_refl → aR,lt_succ_of_lt → aW,lt_succ_self → aX
open Quot renaming mk → aA,ind → aD,sound → aG
open Subtype renaming ext → aB
namespace P460
open OMA.S_mo_460734
theorem Z3 {R:Qg} {M M' M'' N N' N'':Qm R} (f:Qd M M') (g:Qd N N') (f':Qd M' M'') (g':Qd N' N'') (h:Qd M M'') (k:Qd N N'') (hf:∀ x, f'.toFun (f.toFun x)=h.toFun x) (hg:∀ y, g'.toFun (g.toFun y)=k.toFun y) (t:(Qf M N).carrier):(Qa f' g').toFun ((Qa f g).toFun t)=(Qa h k).toFun t:=by
  revert t
  refine aD (fun l => ?_)
  show aA _ ((l.map fun p => (f.toFun p.1, g.toFun p.2)).map fun p => (f'.toFun p.1, g'.toFun p.2))=aA _ (l.map fun p => (h.toFun p.1, k.toFun p.2))
  rw [aQ]
  congr 1
  apply List.map_congr_left
  intro p _
  show (f'.toFun (f.toFun p.1), g'.toFun (g.toFun p.2))=(h.toFun p.1, k.toFun p.2)
  rw [hf, hg]
def Z37 {R:Qg} {S:Qh R} {D:Qp R} (cone:CoalgCone S D) (d:Nat):Qd (D.1 d) (Qc S d) where
  toFun x:=⟨fun i => ((cone.1 i).1 d).toFun x, fun i => cone.2 i d x⟩
  map_add x y:=aB (funext fun i => ((cone.1 i).1 d).2 x y)
  map_smul r x:=aB (funext fun i => ((cone.1 i).1 d).3 r x)
theorem part1:∀ (R:Qg) (S:Qh R) (L:Qk S), (∀ a b t1 t2, Qe S a b t1=Qe S a b t2 → t1=t2) → ∀ (D:Qp R) (cone:CoalgCone S D), ∃ u:Qo D L.toGradedCoalg, (∀ i d x, ((u.1 d).toFun x).1 i=((cone.1 i).1 d).toFun x) ∧ (∀ v:Qo D L.toGradedCoalg, (∀ i d x, ((v.1 d).toFun x).1 i=((cone.1 i).1 d).toFun x) → ∀ d x, (v.1 d).toFun x=(u.1 d).toFun x):=by
  intro R S L hinj D cone
  refine ⟨⟨Z37 cone, fun a b x => ?_, fun x => ?_⟩, fun _ _ _ => rfl, fun v hv d x => ?_⟩
  · apply hinj
    apply aB
    funext i
    show (Qa (Qb S a i) (Qb S b i)).toFun ((Qa (Z37 cone a) (Z37 cone b)).toFun ((D.comul a b).toFun x))=(Qa (Qb S a i) (Qb S b i)).toFun ((L.comul a b).toFun ((Z37 cone (a + b)).toFun x))
    rw [L.8, Z3 _ _ _ _ ((cone.1 i).1 a) ((cone.1 i).1 b) (fun _ => rfl) (fun _ => rfl)]
    exact (cone.1 i).2 a b x
  · show L.counit ((Z37 cone 0).toFun x)=D.counit x
    rw [L.9]
    exact (cone.1 0).3 x
  · apply aB
    funext i
    exact hv i d x
def idR {R:Qg} (M:Qm R):Qd M M:=⟨id, fun _ _ => rfl, fun _ _ => rfl⟩
section Stab
variable {R:Qg} (S:Qh R)
def dn (d:Nat):(m i:Nat) → i ≤ m → ((S.obj m).1 d).carrier → ((S.obj i).1 d).carrier
  | 0, i, h, x => by
      have:i=0:=by omega
      subst this;exact x
  | m + 1, i, h, x =>
      if hi:i=m + 1 then by subst hi;exact x
      else dn d m i (by omega) (((S.2 m).1 d).toFun x)
theorem Z12 (d:Nat):∀ m (h:m ≤ m) (x:((S.obj m).1 d).carrier), dn S d m m h x=x:=by
  intro m
  cases m with
  | zero => intro h x;rfl
  | succ m => intro h x;rw [dn, dif_pos rfl]
theorem Z35 (d:Nat):∀ m i (h:i + 1 ≤ m) (x:((S.obj m).1 d).carrier), ((S.2 i).1 d).toFun (dn S d m (i + 1) h x)=dn S d m i (by omega) x:=by
  intro m
  induction m with
  | zero => intro i h;omega
  | succ m ih =>
    intro i h x
    by_cases hm:i + 1=m + 1
    · have hi:i=m:=by omega
      subst hi
      rw [Z12, dn, dif_neg (by omega), Z12]
    · rw [dn, dif_neg hm, dn, dif_neg (by omega)]
      exact ih i (by omega) _
theorem Z10 (d:Nat) (x y:(Qc S d).carrier) (N:Nat) (hN:x.1 N=y.1 N):∀ k i, i + k=N → x.1 i=y.1 i:=by
  intro k
  induction k with
  | zero => intro i hi;subst hi;exact hN
  | succ k ih =>
    intro i hi
    have h1:=ih (i + 1) (by omega)
    rw [← x.2 i, ← y.2 i, h1]
theorem Z24 (d:Nat) (m i:Nat) (h:i ≤ m) (x:((S.obj (m + 1)).1 d).carrier):dn S d (m + 1) i (by omega) x=dn S d m i h (((S.2 m).1 d).toFun x):=by
  rw [dn, dif_neg (by omega)]
variable (st:Qi S)
def up (d N:Nat) (hN:st.1 d≤N):(k:Nat) → ((S.obj N).1 d).carrier → ((S.obj (N + k)).1 d).carrier
  | 0, c => c
  | k + 1, c => (st.inv d (N + k) (by omega)).toFun (up d N hN k c)
theorem Z44 (d N:Nat) (hN:st.1 d≤N) (c:((S.obj N).1 d).carrier):∀ k, dn S d (N + k) N (by omega) (up S st d N hN k c)=c:=by
  intro k
  induction k with
  | zero => exact Z12 S d N _ c
  | succ k ih =>
    refine aH (Z24 S d (N + k) N (by omega) _) ?_
    show dn S d (N + k) N _ (((S.2 (N + k)).1 d).toFun ((st.inv d (N + k) _).toFun _))=c
    rw [st.right_inv]
    exact ih
def sec (d N:Nat) (hN:st.1 d≤N) (c:((S.obj N).1 d).carrier):(Qc S d).carrier :=
  ⟨fun i => dn S d (N + i) i (by omega) (up S st d N hN i c), fun i => by
    rw [Z35]
    refine aH (Z24 S d (N + i) i (by omega) _) ?_
    show dn S d (N + i) i _ (((S.2 (N + i)).1 d).toFun ((st.inv d (N + i) _).toFun _))=_
    rw [st.right_inv]⟩
theorem Z2 (d N:Nat) (hN:st.1 d≤N) (c:((S.obj N).1 d).carrier):(sec S st d N hN c).1 N=c:=Z44 S st d N hN c N
theorem Z5 (d N:Nat) (hN:st.1 d≤N) (x y:(Qc S d).carrier) (h:x.1 N=y.1 N):x=y:=by
  have hup:∀ j, x.1 (N + j)=y.1 (N + j):=by
    intro j
    induction j with
    | zero => exact h
    | succ j ih =>
      have e1:=st.left_inv d (N + j) (by omega) (x.1 (N + j + 1))
      have e2:=st.left_inv d (N + j) (by omega) (y.1 (N + j + 1))
      exact e1.symm.trans ((congrArg (st.inv d (N + j) (by omega)).toFun ((x.2 (N + j)).trans (ih.trans (y.2 (N + j)).symm))).trans e2)
  apply aB
  funext i
  by_cases hi:i≤N
  · exact Z10 S d x y N h (N - i) i (by omega)
  · have e:=hup (i - N)
    rw [show N + (i - N)=i by omega] at e
    exact e
def Z18 (d N:Nat) (hN:st.1 d≤N):Qd ((S.obj N).1 d) (Qc S d) where
  toFun:=sec S st d N hN
  map_add c₁ c₂:=Z5 S st d N hN _ _ (by
    show (sec S st d N hN _).1 N=((S.obj N).1 d).add ((sec S st d N hN c₁).1 N) ((sec S st d N hN c₂).1 N)
    rw [Z2, Z2, Z2])
  map_smul r c:=Z5 S st d N hN _ _ (by
    show (sec S st d N hN _).1 N=((S.obj N).1 d).smul r ((sec S st d N hN c).1 N)
    rw [Z2, Z2])
theorem Z14 (d N:Nat) (hN:st.1 d≤N) (x:(Qc S d).carrier):sec S st d N hN (x.1 N)=x :=
  Z5 S st d N hN _ _ (Z2 S st d N hN _)
end Stab
theorem Z8 {R:Qg} {M N:Qm R} (f:Qd M M) (g:Qd N N) (hf:∀ x, f.toFun x=x) (hg:∀ y, g.toFun y=y) (t:(Qf M N).carrier):(Qa f g).toFun t=t:=by
  revert t
  refine aD (fun l => ?_)
  show aA _ (l.map fun p => (f.toFun p.1, g.toFun p.2))=aA _ l
  congr 1
  induction l with
  | nil => rfl
  | cons p l ih => rw [aE, ih, hf, hg]
section Stab2
variable {R:Qg} (S:Qh R) (st:Qi S)
theorem Z13 (a b N:Nat) (ha:st.1 a≤N) (hb:st.1 b≤N) (z y:invLimTensorCarrier S a b) (h:z.1 N=y.1 N):z=y:=by
  have hup:∀ j, z.1 (N + j)=y.1 (N + j):=by
    intro j
    induction j with
    | zero => exact h
    | succ j ih =>
      have back:∀ w, (Qa (st.inv a (N + j) (by omega)) (st.inv b (N + j) (by omega))).toFun
          ((Qa ((S.2 (N + j)).1 a) ((S.2 (N + j)).1 b)).toFun w)=w:=fun w => by
        rw [Z3 _ _ _ _ (idR _) (idR _) (fun x => st.left_inv a (N + j) (by omega) x) (fun x => st.left_inv b (N + j) (by omega) x)]
        exact Z8 _ _ (fun _ => rfl) (fun _ => rfl) w
      exact (back _).symm.trans ((congrArg _ ((z.2 (N + j)).trans (ih.trans (y.2 (N + j)).symm))).trans (back _))
  have hdown:∀ k i, i + k=N → z.1 i=y.1 i:=by
    intro k
    induction k with
    | zero => intro i hi;subst hi;exact h
    | succ k ih =>
      intro i hi
      have h1:=ih (i + 1) (by omega)
      rw [← z.2 i, ← y.2 i, h1]
  apply aB
  funext i
  by_cases hi:i≤N
  · exact hdown (N - i) i (by omega)
  · have e:=hup (i - N)
    rw [show N + (i - N)=i by omega] at e
    exact e
include st in
theorem Z36 (a b:Nat):(∀ t1 t2, Qe S a b t1=Qe S a b t2 → t1=t2) ∧ (∀ y, ∃ t, Qe S a b t=y):=by
  have ha:st.1 a ≤ max (st.1 a) (st.1 b):=aI _ _
  have hb:st.1 b ≤ max (st.1 a) (st.1 b):=aJ _ _
  have key:∀ t, (Qa (Z18 S st a _ ha) (Z18 S st b _ hb)).toFun
      ((Qe S a b t).1 (max (st.1 a) (st.1 b)))=t:=fun t => by
    show (Qa (Z18 S st a _ ha) (Z18 S st b _ hb)).toFun ((Qa (Qb S a _) (Qb S b _)).toFun t)=t
    rw [Z3 _ _ _ _ (idR _) (idR _) (fun x => Z14 S st a _ ha x) (fun x => Z14 S st b _ hb x)]
    exact Z8 _ _ (fun _ => rfl) (fun _ => rfl) t
  refine ⟨fun t1 t2 h => ?_, fun y => ⟨(Qa (Z18 S st a _ ha) (Z18 S st b _ hb)).toFun (y.1 (max (st.1 a) (st.1 b))), ?_⟩⟩
  · rw [← key t1, ← key t2, h]
  · apply Z13 S st a b _ ha hb
    show (Qa (Qb S a _) (Qb S b _)).toFun ((Qa (Z18 S st a _ ha) (Z18 S st b _ hb)).toFun (y.1 _))=y.1 _
    rw [Z3 _ _ _ _ (idR _) (idR _) (fun x => Z2 S st a _ ha x) (fun x => Z2 S st b _ hb x)]
    exact Z8 _ _ (fun _ => rfl) (fun _ => rfl) _
end Stab2
theorem Z9 {R:Qg} {M N:Qm R} (f:Qd M N):f.toFun M.zero=N.zero:=by
  have h1:N.add (f.toFun M.zero) (f.toFun M.zero)=N.add (f.toFun M.zero) N.zero:=by
    rw [← f.2, M.zero_add, N.add_comm _ N.zero, N.zero_add]
  have h2:=congrArg (N.add (N.neg (f.toFun M.zero))) h1
  rw [← N.add_assoc, ← N.add_assoc, N.add_comm (N.neg _), N.add_neg_cancel, N.zero_add, N.zero_add] at h2
  exact h2
theorem Z33 {R:Qg} {C0 C0' M M':Qm R} (ε:C0.carrier → R.carrier) (ε':C0'.carrier → R.carrier) ha hs hz ha' hs' hz' (φ:Qd C0 C0') (ψ:Qd M M') (hε:∀ c, ε' (φ.toFun c)=ε c) (t:(Qf C0 M).carrier):ψ.toFun (Qj ε ha hs hz t)=Qj ε' ha' hs' hz' ((Qa φ ψ).toFun t):=by
  revert t
  refine aD (fun l => ?_)
  show ψ.toFun (l.foldr (fun p acc => M.add (M.smul (ε p.1) p.2) acc) M.zero)=(l.map fun p => (φ.toFun p.1, ψ.toFun p.2)).foldr (fun p acc => M'.add (M'.smul (ε' p.1) p.2) acc) M'.zero
  induction l with
  | nil => exact Z9 ψ
  | cons p l ih => rw [aC, aE, aC, ψ.2, ψ.3, ih, hε]
theorem Z32 {R:Qg} {C0 C0' M M':Qm R} (ε:C0.carrier → R.carrier) (ε':C0'.carrier → R.carrier) ha hs hz ha' hs' hz' (φ:Qd C0 C0') (ψ:Qd M M') (hε:∀ c, ε' (φ.toFun c)=ε c) (t:(Qf M C0).carrier):ψ.toFun (Ql ε ha hs hz t)=Ql ε' ha' hs' hz' ((Qa ψ φ).toFun t):=by
  revert t
  refine aD (fun l => ?_)
  show ψ.toFun (l.foldr (fun p acc => M.add (M.smul (ε p.2) p.1) acc) M.zero)=(l.map fun p => (ψ.toFun p.1, φ.toFun p.2)).foldr (fun p acc => M'.add (M'.smul (ε' p.2) p.1) acc) M'.zero
  induction l with
  | nil => exact Z9 ψ
  | cons p l ih => rw [aC, aE, aC, ψ.2, ψ.3, ih, hε]
theorem Z6 {R:Qg} (S:Qh R) (c:(Qc S 0).carrier):∀ j, (S.obj j).counit (c.1 j)=(S.obj 0).counit (c.1 0):=by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [← (S.2 j).3, c.2 j, ih]
section Stab3
variable {R:Qg} (S:Qh R) (st:Qi S)
def Z25 (a b:Nat):Qd (Qc S (a + b)) (Qf (Qc S a) (Qc S b)) where
  toFun x:=(Qa (Z18 S st a _ (aI (st.1 a) (st.1 b))) (Z18 S st b _ (aJ (st.1 a) (st.1 b)))).toFun (((S.obj (max (st.1 a) (st.1 b))).comul a b).toFun (x.1 (max (st.1 a) (st.1 b))))
  map_add x y:=by
    show (Qa _ _).toFun (((S.obj _).comul a b).toFun (((S.obj _).1 (a + b)).add (x.1 _) (y.1 _)))=_
    rw [((S.obj _).comul a b).2, (Qa _ _).2]
  map_smul r x:=by
    show (Qa _ _).toFun (((S.obj _).comul a b).toFun (((S.obj _).1 (a + b)).smul r (x.1 _)))=_
    rw [((S.obj _).comul a b).3, (Qa _ _).3]
theorem Z1 (i a b:Nat) (x:(Qc S (a + b)).carrier):(Qa (Qb S a i) (Qb S b i)).toFun ((Z25 S st a b).toFun x)=((S.obj i).comul a b).toFun (x.1 i):=by
  have ha:=aI (st.1 a) (st.1 b)
  have hb:=aJ (st.1 a) (st.1 b)
  have e:=Z13 S st a b _ ha hb (Qe S a b ((Z25 S st a b).toFun x))
    (Qn S a b x) (by
      show (Qa (Qb S a _) (Qb S b _)).toFun ((Qa (Z18 S st a _ ha) (Z18 S st b _ hb)).toFun (((S.obj _).comul a b).toFun (x.1 _)))=_
      rw [Z3 _ _ _ _ (idR _) (idR _) (fun x => Z2 S st a _ ha x) (fun x => Z2 S st b _ hb x)]
      exact Z8 _ _ (fun _ => rfl) (fun _ => rfl) _)
  exact congrArg (fun z => z.1 i) e
theorem Z38 (d m:Nat) (e:d=m) (x:(Qc S d).carrier) (j:Nat):(@Eq.rec Nat d (fun x _ => (Qc S x).carrier) x m e).1 j=@Eq.rec Nat d (fun x _ => ((S.obj j).1 x).carrier) (x.1 j) m e:=by
  subst e;rfl
def Z19:Qk S where
  comul:=Z25 S st
  counit x:=(S.obj 0).counit (x.1 0)
  counit_add x y:=(S.obj 0).counit_add _ _
  counit_smul r x:=(S.obj 0).counit_smul _ _
  counit_zero:=(S.obj 0).counit_zero
  left_counit d x:=by
    apply Z5 S st d (st.1 d) (aR _)
    show (Qb S d _).toFun (Qj _ _ _ _ _)=_
    refine (Z33 _ ((S.obj (st.1 d)).counit) _ _ _ ((S.obj _).counit_add) ((S.obj _).counit_smul) ((S.obj _).counit_zero) (Qb S 0 _) (Qb S d _) (fun c => Z6 S c _) _).trans ?_
    refine (congrArg (Qj _ _ _ _) (Z1 S st _ 0 d _)).trans ?_
    refine aH (congrArg (fun z => Qj ((S.obj (st.1 d)).counit) ((S.obj _).counit_add) ((S.obj _).counit_smul) ((S.obj _).counit_zero) (((S.obj (st.1 d)).comul 0 d).toFun z)) (Z38 S d (0 + d) _ x _)) ?_
    exact (S.obj _).left_counit d (x.1 _)
  right_counit d x:=by
    apply Z5 S st d (st.1 d) (aR _)
    show (Qb S d _).toFun (Ql _ _ _ _ _)=_
    refine (Z32 _ ((S.obj (st.1 d)).counit) _ _ _ ((S.obj _).counit_add) ((S.obj _).counit_smul) ((S.obj _).counit_zero) (Qb S 0 _) (Qb S d _) (fun c => Z6 S c _) _).trans ?_
    refine (congrArg (Ql _ _ _ _) (Z1 S st _ d 0 _)).trans ?_
    exact (S.obj _).right_counit d (x.1 _)
  compat_comul i a b x:=Z1 S st i a b x
  compat_counit x:=rfl
end Stab3
theorem part2:∀ (R:Qg) (S:Qh R), Qi S → (∀ a b, (∀ t1 t2, Qe S a b t1=Qe S a b t2 → t1=t2) ∧ (∀ y, ∃ t, Qe S a b t=y)) ∧ Nonempty (Qk S) :=
  fun _ S st => ⟨fun a b => Z36 S st a b, ⟨Z19 S st⟩⟩
def fv (n:Nat):Qm f2Ring where
  carrier:=Fin n → Bool
  zero:=fun _ => false
  add u v:=fun k => xor (u k) (v k)
  neg u:=u
  smul r u:=fun k => (r:Bool) && u k
  add_comm _ _:=funext fun _ => aS _ _
  add_assoc _ _ _:=funext fun _ => aF _ _ _
  zero_add _:=funext fun _ => aK _
  add_neg_cancel _:=funext fun _ => aT _
  smul_add _ _ _:=funext fun _ => aL _ _ _
  add_smul _ _ _:=funext fun _ => aM _ _ _
  mul_smul _ _ _:=funext fun _ => aU _ _ _
  one_smul _:=funext fun _ => aV _
def f2m:Qm f2Ring where
  carrier:=Bool
  zero:=false
  add:=xor
  neg u:=u
  smul r u:=(r:Bool) && u
  add_comm:=aS
  add_assoc:=aF
  zero_add:=aK
  add_neg_cancel:=aT
  smul_add:=aL
  add_smul:=aM
  mul_smul:=aU
  one_smul:=aV
def zm:Qm f2Ring where
  carrier:=Unit
  zero:=()
  add _ _:=()
  neg _:=()
  smul _ _:=()
  add_comm _ _:=rfl
  add_assoc _ _ _:=rfl
  zero_add _:=rfl
  add_neg_cancel _:=rfl
  smul_add _ _ _:=rfl
  add_smul _ _ _:=rfl
  mul_smul _ _ _:=rfl
  one_smul _:=rfl
def Z26 (n:Nat):Nat → Qm f2Ring
  | 0 => f2m
  | 1 => fv n
  | 2 => Qf (fv n) (fv n)
  | _ + 3 => zm
def lft (M:Qm f2Ring):Qd M (Qf f2m M) where
  toFun x:=aA _ [(true, x)]
  map_add x y:=aG (TensorRel.add_right (M:=f2m) (N:=M) (true:f2m.carrier) x y [])
  map_smul r x:=(aG (TensorRel.smul_left (M:=f2m) (N:=M) r (true:f2m.carrier) x [])).symm
def rgt (M:Qm f2Ring):Qd M (Qf M f2m) where
  toFun x:=aA _ [(x, true)]
  map_add x y:=aG (TensorRel.add_left (M:=M) (N:=f2m) x y (true:f2m.carrier) [])
  map_smul r x:=rfl
def zh (M A B:Qm f2Ring):Qd M (Qf A B) where
  toFun _:=aA _ []
  map_add _ _:=rfl
  map_smul _ _:=rfl
def idh (M:Qm f2Ring):Qd M M where
  toFun x:=x
  map_add _ _:=rfl
  map_smul _ _:=rfl
def cml (n:Nat) (a b:Nat):Qd (Z26 n (a + b)) (Qf (Z26 n a) (Z26 n b)) :=
  match a with
  | 0 =>
    match b with
    | 0 => lft (Z26 n 0)
    | 1 => lft (Z26 n 1)
    | 2 => lft (Z26 n 2)
    | _ + 3 => zh _ _ _
  | a + 1 =>
    match b with
    | 0 => rgt (Z26 n (a + 1))
    | b + 1 =>
      match a, b with
      | 0, 0 => idh _
      | _, _ => zh _ _ _
theorem Z7 (M:Qm f2Ring) (x:M.carrier):M.add (M.smul true x) M.zero=x:=by
  rw [M.add_comm, M.zero_add];exact M.13 x
def Cn (n:Nat):Qp f2Ring where
  deg:=Z26 n
  comul:=cml n
  counit x:=x
  counit_add _ _:=rfl
  counit_smul _ _:=rfl
  counit_zero:=rfl
  left_counit d x:=by
    match d with
    | 0 => exact Z7 _ x
    | 1 => exact Z7 _ x
    | 2 => exact Z7 _ x
    | _ + 3 => rfl
  right_counit d x:=by
    match d with
    | 0 => show xor (x && true) false=x;cases x <;> rfl
    | _ + 1 => exact Z7 _ x
def res (n:Nat):Qd (fv (n + 1)) (fv n) where
  toFun v:=fun k => v (aN k)
  map_add _ _:=rfl
  map_smul _ _:=rfl
def Z42 (n:Nat):(d:Nat) → Qd (Z26 (n + 1) d) (Z26 n d)
  | 0 => idh f2m
  | 1 => res n
  | 2 => Qa (res n) (res n)
  | _ + 3 => idh zm
def Z41 (n:Nat):Qo (Cn (n + 1)) (Cn n) where
  degMap:=Z42 n
  map_comul a b x:=by
    match a, b with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 0, 2 => rfl
    | 0, _ + 3 => rfl
    | 1, 0 => rfl
    | 2, 0 => rfl
    | _ + 3, 0 => rfl
    | 1, 1 => rfl
    | 1, _ + 2 => rfl
    | _ + 2, _ + 1 => rfl
  map_counit _:=rfl
def S0:Qh f2Ring:=⟨Cn, Z41⟩
def Z11 (n:Nat):Qd (fv n) (fv (n + 1)) where
  toFun v:=fun k => if h:k.val<n then v ⟨k.val, h⟩ else false
  map_add u v:=funext fun k => by
    show (if h:k.val<n then xor (u ⟨k.val, h⟩) (v ⟨k.val, h⟩) else false)=xor (if h:k.val<n then u ⟨k.val, h⟩ else false) (if h:k.val<n then v ⟨k.val, h⟩ else false)
    by_cases h:k.val<n
    · rw [dif_pos h, dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h, dif_neg h];rfl
  map_smul r v:=funext fun k => by
    show (if h:k.val<n then ((r:Bool) && v ⟨k.val, h⟩) else false)=((r:Bool) && if h:k.val<n then v ⟨k.val, h⟩ else false)
    by_cases h:k.val<n
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h];cases (r:Bool) <;> rfl
theorem Z4 (n:Nat) (v:(fv n).carrier):(res n).toFun ((Z11 n).toFun v)=v:=by
  funext k
  exact dif_pos k.isLt
theorem Z16:∀ i d y, ∃ x, ((S0.2 i).1 d).toFun x=y:=by
  intro i d y
  match d with
  | 0 => exact ⟨y, rfl⟩
  | 1 => exact ⟨(Z11 i).toFun y, Z4 i y⟩
  | 2 =>
    refine ⟨(Qa (Z11 i) (Z11 i)).toFun y, ?_⟩
    show (Qa (res i) (res i)).toFun ((Qa (Z11 i) (Z11 i)).toFun y)=y
    exact (Z3 _ _ _ _ (idh _) (idh _) (Z4 i) (Z4 i) y).trans (Z8 _ _ (fun _ => rfl) (fun _ => rfl) y)
  | _ + 3 => exact ⟨(), rfl⟩
def bv (n:Nat):(fv (n + 1)).carrier:=fun j => j.val == n
def Ls:(n:Nat) → List ((fv n).carrier × (fv n).carrier)
  | 0 => []
  | n + 1 => (bv n, bv n)::(Ls n).map (fun p => ((Z11 n).toFun p.1, (Z11 n).toFun p.2))
theorem Z39 (n:Nat):(res n).toFun (bv n)=(fv n).zero:=by
  funext k
  show ((aN k).val == n)=false
  have:(aN k).val≠n:=Nat.ne_of_lt k.isLt
  simp only [beq_eq_false_iff_ne, ne_eq]
  exact this
def omg:(Qc S0 2).carrier :=
  ⟨fun i => aA _ (Ls i), fun i => by
    show aA _ ((Ls (i + 1)).map fun p => ((res i).toFun p.1, (res i).toFun p.2))=aA _ (Ls i)
    have e:(Ls (i + 1)).map (fun p => ((res i).toFun p.1, (res i).toFun p.2)) =
        ((fv i).zero, (fv i).zero)::Ls i:=by
      show ((res i).toFun (bv i), (res i).toFun (bv i))::((Ls i).map _).map _=_
      rw [Z39, aQ]
      congr 1
      have h:((fun p:(fv (i+1)).carrier × (fv (i+1)).carrier => ((res i).toFun p.1, (res i).toFun p.2)) ∘
          fun p:(fv i).carrier × (fv i).carrier => ((Z11 i).toFun p.1, (Z11 i).toFun p.2))=id:=by
        funext p
        show ((res i).toFun ((Z11 i).toFun p.1), (res i).toFun ((Z11 i).toFun p.2))=p
        rw [Z4, Z4]
      rw [h, List.map_id]
    show aA _ ((Ls (i + 1)).map fun p => ((res i).toFun p.1, (res i).toFun p.2))=aA _ (Ls i)
    rw [e]
    exact aG (TensorRel.zero_left _ _)⟩
def lift {n:Nat} (v:(fv n).carrier) (a:Nat):Bool:=if h:a<n then v ⟨a, h⟩ else false
def evN {n:Nat} (a b:Nat) (l:List ((fv n).carrier × (fv n).carrier)):Bool :=
  l.foldr (fun p acc => xor (lift p.1 a && lift p.2 b) acc) false
theorem Z27 {n:Nat} (u v:(fv n).carrier) (a:Nat):lift ((fv n).add u v) a=xor (lift u a) (lift v a):=by
  unfold lift;by_cases h:a<n
  · rw [dif_pos h, dif_pos h, dif_pos h];rfl
  · rw [dif_neg h, dif_neg h, dif_neg h];rfl
theorem Z21 {n:Nat} (r:f2Ring.carrier) (u:(fv n).carrier) (a:Nat):lift ((fv n).smul r u) a=((r:Bool) && lift u a):=by
  unfold lift;by_cases h:a<n
  · rw [dif_pos h, dif_pos h];rfl
  · rw [dif_neg h, dif_neg h];cases (r:Bool) <;> rfl
theorem Z20 {n:Nat} (a:Nat):lift (fv n).zero a=false:=by
  unfold lift;by_cases h:a<n
  · rw [dif_pos h];rfl
  · rw [dif_neg h]
theorem Z15 {n:Nat} (v:(fv n).carrier) (a:Nat):lift ((Z11 n).toFun v) a=lift v a:=by
  unfold lift
  by_cases h:a<n
  · rw [dif_pos (aW h), dif_pos h];exact dif_pos h
  · rw [dif_neg h]
    by_cases h':a<n + 1
    · rw [dif_pos h'];exact dif_neg h
    · rw [dif_neg h']
theorem Z22 (n a:Nat):lift (bv n) a=(a == n):=by
  unfold lift
  by_cases h:a<n + 1
  · rw [dif_pos h];rfl
  · rw [dif_neg h]
    have:a≠n:=fun e => h (e ▸ aX n)
    exact (beq_eq_false_iff_ne.mpr this).symm
theorem Z23 {n:Nat} (a b:Nat) (l1 l2:List ((fv n).carrier × (fv n).carrier)):evN a b (l1++l2)=xor (evN a b l1) (evN a b l2):=by
  induction l1 with
  | nil => show evN a b l2=xor false (evN a b l2);cases evN a b l2 <;> rfl
  | cons p t ih =>
    show xor _ (evN a b (t++l2))=xor (xor _ (evN a b t)) _
    rw [ih, aF]
theorem Z30 {n:Nat} (a b:Nat) (l1 l2:List ((fv n).carrier × (fv n).carrier)) (h:TensorRel (fv n) (fv n) l1 l2):evN a b l1=evN a b l2:=by
  induction h with
  | swap p q u v =>
    rw [Z23, Z23]
    exact congrArg (xor _) (Bool.xor_left_comm _ _ _)
  | cong_cons p _ ih => exact congrArg (xor _) ih
  | smul_left r m =>
    simp only [evN, aC, Z21];cases (r:Bool) <;> cases lift m a <;> rfl
  | _ =>
    simp only [evN, aC, Z27, Z20, aM, aL, aF, Bool.and_false, Bool.false_and, aK]
def Phi {n:Nat} (a b:Nat):(Qf (fv n) (fv n)).carrier → Bool :=
  Quot.lift (evN a b) (fun _ _ h => Z30 a b _ _ h)
theorem Z17 {n:Nat} (a b:Nat) (l:List ((fv n).carrier × (fv n).carrier)):evN a b (l.map fun p => ((Z11 n).toFun p.1, (Z11 n).toFun p.2))=evN a b l:=by
  induction l with
  | nil => rfl
  | cons p t ih =>
    show xor _ (evN a b (t.map _))=xor _ (evN a b t)
    rw [ih, Z15, Z15]
theorem Z40 (n a b:Nat):evN a b (Ls n)=(decide (a=b) && decide (a<n)):=by
  induction n with
  | zero => cases decide (a=b) <;> rfl
  | succ n ih =>
    show xor (lift (bv n) a && lift (bv n) b) (evN a b ((Ls n).map _))=_
    rw [Z17, ih, Z22, Z22]
    by_cases hab:a=b
    · subst hab
      by_cases han:a=n
      · subst han;simp
      · have:¬ a<a + 0 + 1 → False:=fun _ => by omega
        by_cases hl:a<n
        · simp [han, hl, aW hl]
        · have:¬ a<n + 1:=by omega
          simp [han, hl, this]
    · by_cases han:a=n
      · subst han
        have hb:(b == a)=false:=beq_eq_false_iff_ne.mpr (fun e => hab e.symm)
        simp [hab, hb]
      · simp [hab, han]
theorem Z29 {n:Nat} (a a' b:Nat) (l:List ((fv n).carrier × (fv n).carrier)) (h:l.map (fun p => lift p.1 a)=l.map (fun p => lift p.1 a')):evN a b l=evN a' b l:=by
  induction l with
  | nil => rfl
  | cons p t ih =>
    simp only [aE, List.cons.injEq] at h
    show xor _ (evN a b t)=xor _ (evN a' b t)
    rw [h.1, ih h.2]
theorem Z28 (p:Nat → Bool) (S:List Nat):(S.filter p).length + (S.filter (fun x => !p x)).length=S.length:=by
  induction S with
  | nil => rfl
  | cons x t ih =>
    cases hx:p x
    · simp [hx];omega
    · simp [hx];omega
theorem Z34 (p:Nat → Bool) (S:List Nat) (h:S.Nodup):(S.filter p).Nodup:=by
  induction S with
  | nil => exact h
  | cons x t ih =>
    rw [aO] at h
    rw [List.filter_cons]
    split
    · rw [aO]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩
    · exact ih h.2
theorem php (m:Nat):∀ (g:Nat → List Bool), (∀ a, (g a).length=m) → ∀ S:List Nat, S.Nodup → 2^m<S.length → ∃ a a', a∈S∧a'∈S∧a≠a'∧g a=g a':=by
  induction m with
  | zero =>
    intro g hg S hS hl
    match S, hS, hl with
    | a::a'::r, hS, _ =>
      rw [aO] at hS
      refine ⟨a, a', aP, List.mem_cons_of_mem _ aP, fun e => hS.1 (e ▸ aP), ?_⟩
      rw [aY (hg a), aY (hg a')]
  | succ m ih =>
    intro g hg S hS hl
    have hs:∀ a, g a=(g a).headD false::(g a).tail:=fun a => by
      have:=hg a
      cases e:g a with
      | nil => rw [e] at this;cases this
      | cons => rfl
    have:=Z28 (fun a => (g a).headD false) S
    have hp:2^(m + 1)=2^m + 2^m:=by rw [Nat.pow_succ];omega
    have K:∀ q:Nat → Bool, (∀ a a', q a=true → q a'=true → (g a).headD false=(g a').headD false) →
        2^m<(S.filter q).length → ∃ a a', a∈S∧a'∈S∧a≠a'∧g a=g a':=fun q hq h1 => by
      obtain ⟨a, a', ha, ha', hne, he⟩:=ih (fun a => (g a).tail) (fun a => by rw [List.length_tail, hg a];rfl) _ (Z34 q S hS) h1
      have e1:=List.mem_filter.mp ha
      have e2:=List.mem_filter.mp ha'
      exact ⟨a, a', e1.1, e2.1, hne, by rw [hs a, hs a', hq a a' e1.2 e2.2];exact congrArg _ he⟩
    by_cases h1:2^m<(S.filter fun a => (g a).headD false).length
    · exact K _ (fun a a' e1 e2 => e1.trans e2.symm) h1
    · exact K (fun a => !(g a).headD false) (fun a a' e1 e2 => by
        revert e1 e2;cases (g a).headD false <;> cases (g a').headD false <;> simp) (by omega)
theorem Z31:∀ t:(Qf (Qc S0 1) (Qc S0 1)).carrier, Qe S0 1 1 t≠Qn S0 1 1 omg:=by
  refine aD (fun l => ?_)
  intro heq
  let i:=2^l.length + 1
  have key:∀ a b, evN (n:=i) a b (l.map fun p => (p.1.1 i, p.2.1 i)) =
      (decide (a=b) && decide (a < i)):=fun a b => by
    have:=congrArg (fun z => Phi (n:=i) a b (z.1 i)) heq
    rw [<- Z40 i a b]
    exact this
  let g:Nat → List Bool:=fun a => (l.map fun p => (p.1.1 i, p.2.1 i)).map (fun p => lift p.1 a)
  have hg:∀ a, (g a).length=l.length:=fun a => by
    show ((l.map _).map _).length=_
    rw [aZ, aZ]
  have hS:2^l.length<(bA i).length:=by
    rw [List.length_range];exact aX _
  obtain ⟨a, a', ha, ha', hne, he⟩:=php l.length g hg (bA i) List.nodup_range hS
  have e:=Z29 (n:=i) a a' a _ he
  have e3:(decide (a=a) && decide (a < i))=(decide (a'=a) && decide (a' < i)) :=
    (key a a).symm.trans (e.trans (key a' a))
  have hai:a < i:=List.mem_range.mp ha
  have hne':a'≠a:=fun h => hne h.symm
  simp [hai, hne'] at e3
theorem Z43 (L:Qk S0):False:=by
  apply Z31 ((L.comul 1 1).toFun omg)
  apply aB
  funext i
  exact L.8 i 1 1 omg
theorem part3:∃ S:Qh f2Ring, (∀ i d y, ∃ x, ((S.2 i).1 d).toFun x=y) ∧ (∃ ω:(Qc S 2).carrier, ∀ t:(Qf (Qc S 1) (Qc S 1)).carrier, Qe S 1 1 t≠Qn S 1 1 ω) ∧ (Qk S → False) :=
  ⟨S0, Z16, ⟨omg, Z31⟩, Z43⟩
end P460
theorem OMA.solution : type_of% @OMA.S_mo_460734.main := ⟨P460.part1, P460.part2, P460.part3⟩
