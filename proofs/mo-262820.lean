import OMAStatements.S_mo_262820

namespace OMA.S_mo_262820.Proof
open OMA.S_mo_262820
open OMA.S_mo_262820 renaming coboundary → Qa,barFace → Qb,altSign → Qc,finSum → Qd,Cochain → Qe,infMap → Qf,cupProd → Qg,takeTuple → Qh,dropTuple → Qi,IsCoboundary → Qj,IsCocycle → Qk,IsGroupHom → Ql,evalPairing → Qm,z2Add → Qn,prodMul → Qo,IsAbGroup → Qp,z2Cocycle2 → Qq,extMul → Qr,IsGroup → Qs,z2Cocycle1 → Qt,IsNorm2Cocycle → Qu
section Gen
variable {M:Type} [Lean.Grind.IntModule M]
lemma Z27:∀ {m:Nat} (f g:Fin m->M),
   Qd (0:M) (λ a b=>a+b) (λ i=>f i+g i) =
     Qd (0:M) (λ a b=>a+b) f+Qd (0:M) (λ a b=>a+b) g
 | 0,_,_=>by show (0:M)=0+0; grind
 | m+1,f,g=>by
   show f ⟨0,_⟩+g ⟨0,_⟩+Qd (0:M) (λ a b=>a+b)
       (λ k:Fin m=>f ⟨k.1+1,Nat.succ_lt_succ k.2⟩+g ⟨k.1+1,Nat.succ_lt_succ k.2⟩) =
     (f ⟨0,_⟩+Qd (0:M) (λ a b=>a+b) (λ k:Fin m=>f ⟨k.1+1,Nat.succ_lt_succ k.2⟩)) +
     (g ⟨0,_⟩+Qd (0:M) (λ a b=>a+b) (λ k:Fin m=>g ⟨k.1+1,Nat.succ_lt_succ k.2⟩))
   rw [Z27]
   grind
lemma Z20:∀ {m:Nat} (f:Fin m->M),(∀ i,f i=0) ->
   Qd (0:M) (λ a b=>a+b) f=0
 | 0,_,_=>rfl
 | m+1,f,h=>by
   show f ⟨0,_⟩+Qd (0:M) (λ a b=>a+b) (λ k:Fin m=>f ⟨k.1+1,Nat.succ_lt_succ k.2⟩)=0
   rw [Z20 _ (λ i=>h _),h]
   grind
lemma Z30:∀ {m:Nat} (f:Fin m->M),
   Qd (0:M) (λ a b=>a+b) (λ i => -f i) = -Qd (0:M) (λ a b=>a+b) f
 | 0,_=>by show (0:M) = -0; grind
 | m+1,f=>by
   show -f ⟨0,_⟩+Qd (0:M) (λ a b=>a+b) (λ k:Fin m => -f ⟨k.1+1,Nat.succ_lt_succ k.2⟩) =
     -(f ⟨0,_⟩+Qd (0:M) (λ a b=>a+b) (λ k:Fin m=>f ⟨k.1+1,Nat.succ_lt_succ k.2⟩))
   rw [Z30]
   grind
lemma Z1 {m:Nat} (f g:Fin m->M) (h:∀ i,f i=g i) :
   Qd (0:M) (λ a b=>a+b) f=Qd (0:M) (λ a b=>a+b) g:=by
 have hw:f=g:=funext h; rw [hw]
lemma Z31:∀ {m k:Nat} (f:Fin m->Fin k->M),
   Qd (0:M) (λ a b=>a+b) (λ i=>Qd (0:M) (λ a b=>a+b) (λ j=>f i j)) =
     Qd (0:M) (λ a b=>a+b) (λ j=>Qd (0:M) (λ a b=>a+b) (λ i=>f i j))
 | 0,k,f=>by
   rw [Z20 (λ j:Fin k=>Qd (0:M) (λ a b=>a+b) (λ i:Fin 0=>f i j))
     (λ j=>rfl)]
   rfl
 | m+1,k,f=>by
   show Qd (0:M) (λ a b=>a+b) (λ j=>f ⟨0,_⟩ j) +
       Qd (0:M) (λ a b=>a+b) (λ i:Fin m=>Qd (0:M) (λ a b=>a+b) (λ j=>f ⟨i.1+1,Nat.succ_lt_succ i.2⟩ j))=_
   rw [Z31 (λ (i:Fin m) j=>f ⟨i.1+1,Nat.succ_lt_succ i.2⟩ j),<- Z27]
   rfl
lemma Z15:∀ {m:Nat} (f:Fin (m+1)->M),
   Qd (0:M) (λ a b=>a+b) f =
     Qd (0:M) (λ a b=>a+b) (λ i:Fin m=>f i.castSucc)+f (Fin.last m)
 | 0,f=>by
   show f ⟨0,_⟩+0=0+f ⟨0,_⟩
   grind
 | m+1,f=>by
   show f ⟨0,_⟩+Qd (0:M) (λ a b=>a+b) (λ k:Fin (m+1)=>f ⟨k.1+1,Nat.succ_lt_succ k.2⟩) =
     (f ⟨0,_⟩+Qd (0:M) (λ a b=>a+b)
       (λ k:Fin m=>f ⟨k.1+1,Nat.succ_lt_succ (Nat.lt_succ_of_lt k.2)⟩))+f ⟨m+1,_⟩
   rw [Z15 (λ k:Fin (m+1)=>f ⟨k.1+1,Nat.succ_lt_succ k.2⟩)]
   show f ⟨0,_⟩+(Qd (0:M) (λ a b=>a+b)
       (λ k:Fin m=>f ⟨k.1+1,Nat.succ_lt_succ (Nat.lt_succ_of_lt k.2)⟩)+f ⟨m+1,_⟩)=_
   grind
lemma Z38 (x:M):Qc (λ x:M => -x) 0 x=x:=rfl
lemma Z2 (k:Nat) (x:M) :
   Qc (λ x:M => -x) (k+1) x = -(Qc (λ x:M => -x) k x):=by
 unfold Qc; rcases Nat.mod_two_eq_zero_or_one k with h | h
 . have h1:(k+1) % 2=1:=by omega
   simp only [h,h1]
   grind
 . have h1:(k+1) % 2=0:=by omega
   simp only [h,h1]
   grind
lemma Z43 (k:Nat) (x y:M) :
   Qc (λ x:M => -x) k (x+y) =
     Qc (λ x:M => -x) k x+Qc (λ x:M => -x) k y:=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw [Z2,Z2,Z2,ih]; grind
lemma Z55 (k:Nat) (x:M) :
   Qc (λ x:M => -x) k (-x) = -(Qc (λ x:M => -x) k x):=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw [Z2,Z2,ih]
lemma Z25 (k:Nat):Qc (λ x:M => -x) k (0:M)=0:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [Z2,ih]; grind
lemma Z28 (k l:Nat) (x:M) :
   Qc (λ x:M => -x) k (Qc (λ x:M => -x) l x) =
     Qc (λ x:M => -x) (k+l) x:=by
 induction k with
 | zero=>rw [Nat.zero_add]; rfl
 | succ k ih=>rw [Z2,ih,Nat.succ_add,Z2]
lemma Z35 (k:Nat):∀ {m:Nat} (f:Fin m->M),
   Qc (λ x:M => -x) k (Qd (0:M) (λ a b=>a+b) f) =
     Qd (0:M) (λ a b=>a+b) (λ i=>Qc (λ x:M => -x) k (f i))
 | 0,_=>Z25 k
 | m+1,f=>by
   show Qc (λ x:M => -x) k (f ⟨0,_⟩+Qd (0:M) (λ a b=>a+b)
       (λ i:Fin m=>f ⟨i.1+1,Nat.succ_lt_succ i.2⟩))=_
   rw [Z43,Z35 k]; rfl
end Gen
lemma Z33 {G:Type} (Bb:G->G->G)
   (hh:∀ x y w,Bb (Bb x y) w=Bb x (Bb y w))
   (n:Nat) (j a:Fin (n+2)) (hx:j.val <= a.val) (g:Fin (n+2)->G) :
   Qb Bb n j (Qb Bb (n+1) a.succ g) =
     Qb Bb n a (Qb Bb (n+1) j.castSucc g):=by
 funext k; obtain ⟨j,hj⟩:=j; obtain ⟨a,ha⟩:=a; obtain ⟨k,hk⟩:=k; simp only [Qb,Fin.succ_mk,Fin.castSucc_mk] at hx ⊢
 repeat' split
 all_goals first
   | rfl
   | (exfalso; omega)
   | (apply hh)
   | (exact (hh _ _ _).symm)
   | (apply congrArg g; apply Fin.ext; dsimp only; omega)
   | (congr 1 <;> (apply congrArg g; apply Fin.ext; dsimp only; omega))
lemma Z6 {M:Type} [Lean.Grind.IntModule M] {m:Nat} (f:Fin (m+1)->M) :
   Qd (0:M) (λ a b=>a+b) f =
     f ⟨0,Nat.zero_lt_succ m⟩+Qd (0:M) (λ a b=>a+b)
       (λ k:Fin m=>f ⟨k.1+1,Nat.succ_lt_succ k.2⟩):=rfl
section DD
variable {M:Type} [Lean.Grind.IntModule M]
lemma dd {G:Type} (Bb:G->G->G)
   (hh:∀ x y w,Bb (Bb x y) w=Bb x (Bb y w))
   (n:Nat) (f:Qe G M n) (g:Fin (n+2)->G) :
   Qa Bb (0:M) (λ a b=>a+b) (λ x => -x) (n+1)
     (Qa Bb (0:M) (λ a b=>a+b) (λ x => -x) n f) g=0:=by
 have hX:Qa Bb (0:M) (λ a b=>a+b) (λ x => -x) (n+1)
     (Qa Bb (0:M) (λ a b=>a+b) (λ x => -x) n f) g =
     Qd (0:M) (λ a b=>a+b) (λ i:Fin (n+3) =>
       Qd (0:M) (λ a b=>a+b) (λ j:Fin (n+2) =>
         Qc (λ x:M => -x) (i.1+j.1)
           (f (Qb Bb n j (Qb Bb (n+1) i g))))):=by
   unfold Qa; apply Z1; intro i; rw [Z35]; apply Z1; intro j; rw [Z28]
 rw [hX]
 have hm:∀ (i:Fin (n+3)) (j:Fin (n+2)),
     Qc (λ x:M => -x) (i.1+j.1) (f (Qb Bb n j (Qb Bb (n+1) i g))) =
     (if j.1 < i.1 then Qc (λ x:M => -x) (i.1+j.1)
         (f (Qb Bb n j (Qb Bb (n+1) i g))) else 0) +
     (if j.1 < i.1 then 0 else Qc (λ x:M => -x) (i.1+j.1)
         (f (Qb Bb n j (Qb Bb (n+1) i g)))):=by
   intro i j; by_cases h:j.1 < i.1
   . rw [if_pos h,if_pos h]; grind
   . rw [if_neg h,if_neg h]; grind
 rw [Z1 _ _ (λ i=>by rw [Z1 _ _ (λ j=>hm i j),Z27])]
 rw [Z27]
 have hL:Qd (0:M) (λ a b=>a+b) (λ i:Fin (n+3) =>
     Qd (0:M) (λ a b=>a+b) (λ j:Fin (n+2) =>
       if j.1 < i.1 then Qc (λ x:M => -x) (i.1+j.1)
         (f (Qb Bb n j (Qb Bb (n+1) i g))) else 0)) =
     -Qd (0:M) (λ a b=>a+b) (λ a:Fin (n+2) =>
       Qd (0:M) (λ a b=>a+b) (λ j:Fin (n+2) =>
         if j.1 <= a.1 then Qc (λ x:M => -x) (a.1+j.1)
           (f (Qb Bb n a (Qb Bb (n+1) j.castSucc g))) else 0)):=by
   rw [Z6,Z20 (λ j:Fin (n+2)=>_) (λ j=>if_neg (Nat.not_lt_zero _)),
     <- Z30]
   have h0:∀ x:M,0+x=x:=λ x=>by grind
   rw [h0]; apply Z1; intro a; rw [<- Z30]; apply Z1; intro j; by_cases h:j.1 <= a.1
   . rw [if_pos (show j.1 < a.1+1 by omega),if_pos h]
     have hs:=Z33 Bb hh n j a h g; have e1:(⟨a.1+1,Nat.succ_lt_succ a.2⟩:Fin (n+3))=a.succ:=rfl
     rw [e1,hs,Fin.val_succ,show a.1+1+j.1=(a.1+j.1)+1 by omega,Z2]
   . rw [if_neg (show ¬ j.1 < a.1+1 by omega),if_neg h]
     grind
 have hU:Qd (0:M) (λ a b=>a+b) (λ i:Fin (n+3) =>
     Qd (0:M) (λ a b=>a+b) (λ j:Fin (n+2) =>
       if j.1 < i.1 then 0 else Qc (λ x:M => -x) (i.1+j.1)
         (f (Qb Bb n j (Qb Bb (n+1) i g))))) =
     Qd (0:M) (λ a b=>a+b) (λ a:Fin (n+2) =>
       Qd (0:M) (λ a b=>a+b) (λ j:Fin (n+2) =>
         if j.1 <= a.1 then Qc (λ x:M => -x) (a.1+j.1)
           (f (Qb Bb n a (Qb Bb (n+1) j.castSucc g))) else 0)):=by
   rw [Z15,Z20 (λ j:Fin (n+2)=>_)
     (λ j=>if_pos (show j.1 < (Fin.last (n+2)).1 by simp only [Fin.val_last]; omega))]
   have h0:∀ x:M,x+0=x:=λ x=>by grind
   rw [h0,Z31]; apply Z1; intro a; apply Z1; intro b; by_cases h:b.1 <= a.1
   . rw [if_neg (show ¬ a.1 < (Fin.castSucc b).1 by simp only [Fin.val_castSucc]; omega),if_pos h,
       Nat.add_comm]
     rfl
   . rw [if_pos (show a.1 < (Fin.castSucc b).1 by simp only [Fin.val_castSucc]; omega),if_neg h]
 rw [hL,hU]
 grind
end DD
lemma Z36 {M:Type} [Lean.Grind.IntModule M] {m m':Nat} (h:m=m') (f:Fin m'->M) :
   Qd (0:M) (λ a b=>a+b) f =
     Qd (0:M) (λ a b=>a+b) (λ i:Fin m=>f ⟨i.1,h ▸ i.2⟩):=by
 subst h; rfl
lemma Z22 {M:Type} [Lean.Grind.IntModule M] (a:Nat):∀ (b:Nat) (f:Fin (a+b)->M),
   Qd (0:M) (λ x y=>x+y) f =
     Qd (0:M) (λ x y=>x+y) (λ i:Fin a=>f ⟨i.1,Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩) +
     Qd (0:M) (λ x y=>x+y) (λ j:Fin b=>f ⟨a+j.1,Nat.add_lt_add_left j.2 a⟩)
 | 0,f=>by
   show Qd (0:M) (λ x y=>x+y) f=Qd (0:M) (λ x y=>x+y) (λ i:Fin a=>f ⟨i.1,_⟩)+0
   have h0:∀ x:M,x+0=x:=λ x=>by grind
   rw [h0]; rfl
 | b+1,f=>by
   rw [Z15 (m:=a+b) f,Z22 a b (λ i=>f i.castSucc),Z15 (λ j:Fin (b+1)=>f ⟨a+j.1,_⟩)]
   have e:f (Fin.last (a+b))=f ⟨a+(Fin.last b).1,Nat.add_lt_add_left (Fin.last b).2 a⟩:=rfl; rw [e]
   exact Lean.Grind.AddCommMonoid.add_assoc _ _ _
section Pair
variable {A B M:Type} [Lean.Grind.IntModule A] [Lean.Grind.IntModule B] [Lean.Grind.IntModule M]
variable (Bc:A->B->M) (hb:∀ a1 a2 b,Bc (a1+a2) b=Bc a1 b+Bc a2 b)
 (hd:∀ a b1 b2,Bc a (b1+b2)=Bc a b1+Bc a b2)
include hb in
lemma Z4 (b:B):Bc 0 b=0:=by
 have h:=hb 0 0 b; have h0:(0:A)+0=0:=by grind
 rw [h0] at h
 grind
include hd in
lemma Z3 (a:A):Bc a 0=0:=by
 have h:=hd a 0 0; have h0:(0:B)+0=0:=by grind
 rw [h0] at h
 grind
include hb in
lemma Z18 (a:A) (b:B):Bc (-a) b = -Bc a b:=by
 have h:=hb (-a) a b; have h0:-a+a=0:=by grind
 rw [h0,Z4 Bc hb] at h
 grind
include hd in
lemma Z16 (a:A) (b:B):Bc a (-b) = -Bc a b:=by
 have h:=hd a (-b) b; have h0:-b+b=0:=by grind
 rw [h0,Z3 Bc hd] at h
 grind
include hb in
lemma Z12 (k:Nat) (a:A) (b:B) :
   Bc (Qc (λ x:A => -x) k a) b=Qc (λ x:M => -x) k (Bc a b):=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw [Z2,Z2,Z18 Bc hb,ih]
include hd in
lemma Z9 (k:Nat) (a:A) (b:B) :
   Bc a (Qc (λ x:B => -x) k b)=Qc (λ x:M => -x) k (Bc a b):=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw [Z2,Z2,Z16 Bc hd,ih]
include hb in
lemma Z11:∀ {m:Nat} (f:Fin m->A) (b:B),
   Bc (Qd (0:A) (λ x y=>x+y) f) b =
     Qd (0:M) (λ x y=>x+y) (λ i=>Bc (f i) b)
 | 0,_,b=>Z4 Bc hb b
 | m+1,f,b=>by rw [Z6,Z6,hb,Z11]
include hd in
lemma Z8:∀ {m:Nat} (a:A) (f:Fin m->B),
   Bc a (Qd (0:B) (λ x y=>x+y) f) =
     Qd (0:M) (λ x y=>x+y) (λ i=>Bc a (f i))
 | 0,a,_=>Z3 Bc hd a
 | m+1,a,f=>by rw [Z6,Z6,hd,Z8]
end Pair
section Tup
variable {G:Type} (Bb:G->G->G) (p q:Nat) (g:Fin (p+q+1)->G)
lemma Z51 (i:Fin (p+1)) :
   Qh p q (Qb Bb (p+q) ⟨i.1,by omega⟩ g) =
     Qb Bb p i.castSucc (Qh (p+1) q (λ k=>g ⟨k.1,by omega⟩)):=by
 funext k; obtain ⟨i,hi⟩:=i; obtain ⟨k,hk⟩:=k; simp only [Qh,Qb,Fin.castSucc_mk]
 repeat' split
 all_goals first
   | rfl
   | (exfalso; omega)
   | (apply congrArg g; apply Fin.ext; dsimp only; omega)
   | (congr 1 <;> (apply congrArg g; apply Fin.ext; dsimp only; omega))
lemma Z50 (i:Fin (p+1)) :
   Qi p q (Qb Bb (p+q) ⟨i.1,by omega⟩ g) =
     Qi (p+1) q (λ k=>g ⟨k.1,by omega⟩):=by
 funext k; obtain ⟨i,hi⟩:=i; obtain ⟨k,hk⟩:=k; simp only [Qi,Qb]
 repeat' split
 all_goals first
   | rfl
   | (exfalso; omega)
   | (apply congrArg g; apply Fin.ext; dsimp only; omega)
   | (congr 1 <;> (apply congrArg g; apply Fin.ext; dsimp only; omega))
lemma Z49 (j:Fin (q+1)) :
   Qh p q (Qb Bb (p+q) ⟨p+1+j.1,by omega⟩ g)=Qh p (q+1) g:=by
 funext k; obtain ⟨j,hj⟩:=j; obtain ⟨k,hk⟩:=k; simp only [Qh,Qb]
 repeat' split
 all_goals first
   | rfl
   | (exfalso; omega)
   | (apply congrArg g; apply Fin.ext; dsimp only; omega)
   | (congr 1 <;> (apply congrArg g; apply Fin.ext; dsimp only; omega))
lemma Z48 (j:Fin (q+1)) :
   Qi p q (Qb Bb (p+q) ⟨p+1+j.1,by omega⟩ g) =
     Qb Bb q ⟨j.1+1,by omega⟩ (Qi p (q+1) g):=by
 funext k; obtain ⟨j,hj⟩:=j; obtain ⟨k,hk⟩:=k; simp only [Qi,Qb]
 repeat' split
 all_goals first
   | rfl
   | (exfalso; omega)
   | (apply congrArg g; apply Fin.ext; dsimp only; omega)
   | (congr 1 <;> (apply congrArg g; apply Fin.ext; dsimp only; omega))
lemma Z47 :
   Qb Bb p (Fin.last (p+1)) (Qh (p+1) q (λ k=>g ⟨k.1,by omega⟩)) =
     Qh p (q+1) g:=by
 funext k; obtain ⟨k,hk⟩:=k; simp only [Qh,Qb,Fin.val_last]
 repeat' split
 all_goals first
   | rfl
   | (exfalso; omega)
   | (apply congrArg g; apply Fin.ext; dsimp only; omega)
   | (congr 1 <;> (apply congrArg g; apply Fin.ext; dsimp only; omega))
lemma Z46 :
   Qb Bb q ⟨0,by omega⟩ (Qi p (q+1) g) =
     Qi (p+1) q (λ k=>g ⟨k.1,by omega⟩):=by
 funext k; obtain ⟨k,hk⟩:=k; simp only [Qi,Qb]
 repeat' split
 all_goals first
   | rfl
   | (exfalso; omega)
   | (apply congrArg g; apply Fin.ext; dsimp only; omega)
   | (congr 1 <;> (apply congrArg g; apply Fin.ext; dsimp only; omega))
end Tup
section Leib
variable {A B M:Type} [Lean.Grind.IntModule A] [Lean.Grind.IntModule B] [Lean.Grind.IntModule M]
lemma Z19 {G:Type} (Bb:G->G->G) (Bc:A->B->M)
   (hb:∀ a1 a2 b,Bc (a1+a2) b=Bc a1 b+Bc a2 b)
   (hd:∀ a b1 b2,Bc a (b1+b2)=Bc a b1+Bc a b2)
   (p q:Nat) (α:Qe G A p) (β:Qe G B q) (g:Fin (p+q+1)->G) :
   Qa Bb (0:M) (λ a b=>a+b) (λ x => -x) (p+q) (Qg Bc p q α β) g =
     Qg Bc (p+1) q (Qa Bb (0:A) (λ a b=>a+b) (λ x => -x) p α) β
         (λ i=>g ⟨i.1,by omega⟩) +
       Qc (λ x:M => -x) p
         (Qg Bc p (q+1) α (Qa Bb (0:B) (λ a b=>a+b) (λ x => -x) q β) g):=by
 have hu:Qa Bb (0:M) (λ a b=>a+b) (λ x => -x) (p+q) (Qg Bc p q α β) g =
     Qd (0:M) (λ a b=>a+b) (λ i:Fin (p+1) =>
       Qc (λ x:M => -x) i.1
         (Bc (α (Qb Bb p i.castSucc (Qh (p+1) q (λ k=>g ⟨k.1,by omega⟩))))
           (β (Qi (p+1) q (λ k=>g ⟨k.1,by omega⟩))))) +
     Qd (0:M) (λ a b=>a+b) (λ j:Fin (q+1) =>
       Qc (λ x:M => -x) (p+(j.1+1))
         (Bc (α (Qh p (q+1) g))
           (β (Qb Bb q ⟨j.1+1,by omega⟩ (Qi p (q+1) g))))):=by
   unfold Qa Qg; rw [Z36 (show (p+1)+(q+1)=p+q+2 by omega),Z22 (p+1) (q+1)]
   congr 1
   . apply Z1
     intro i; rw [Z51 Bb p q g i,Z50 Bb p q g i]
   . apply Z1
     intro j; have e1:=Z49 Bb p q g j; have e2:=Z48 Bb p q g j
     have e3:(⟨(⟨p+1+j.1,Nat.add_lt_add_left j.2 (p+1)⟩:Fin ((p+1)+(q+1))).1,
         by omega⟩:Fin (p+q+2))=⟨p+1+j.1,by omega⟩:=rfl
     rw [e3,e1,e2]; congr 1; show p+1+j.1=p+(j.1+1); omega
 have hy:Qg Bc (p+1) q (Qa Bb (0:A) (λ a b=>a+b) (λ x => -x) p α) β
       (λ i=>g ⟨i.1,by omega⟩) =
     Qd (0:M) (λ a b=>a+b) (λ i:Fin (p+1) =>
       Qc (λ x:M => -x) i.1
         (Bc (α (Qb Bb p i.castSucc (Qh (p+1) q (λ k=>g ⟨k.1,by omega⟩))))
           (β (Qi (p+1) q (λ k=>g ⟨k.1,by omega⟩))))) +
     Qc (λ x:M => -x) (p+1)
       (Bc (α (Qh p (q+1) g)) (β (Qi (p+1) q (λ k=>g ⟨k.1,by omega⟩)))):=by
   unfold Qg Qa; rw [Z11 Bc hb,Z15]; congr 1
   . apply Z1
     intro i; rw [Z12 Bc hb]; rfl
   . rw [Z12 Bc hb,Fin.val_last,Z47 Bb p q g]
 have hC:Qc (λ x:M => -x) p
       (Qg Bc p (q+1) α (Qa Bb (0:B) (λ a b=>a+b) (λ x => -x) q β) g) =
     Qc (λ x:M => -x) p
       (Bc (α (Qh p (q+1) g)) (β (Qi (p+1) q (λ k=>g ⟨k.1,by omega⟩)))) +
     Qd (0:M) (λ a b=>a+b) (λ j:Fin (q+1) =>
       Qc (λ x:M => -x) (p+(j.1+1))
         (Bc (α (Qh p (q+1) g))
           (β (Qb Bb q ⟨j.1+1,by omega⟩ (Qi p (q+1) g))))):=by
   unfold Qg Qa; rw [Z8 Bc hd,Z35,Z6]; congr 1
   . rw [Z9 Bc hd,Z28,Nat.add_zero,Z46 Bb p q g]
   . apply Z1
     intro j; rw [Z9 Bc hd,Z28]
 rw [hu,hy,hC,Z2]
 grind
end Leib
lemma Z24 {G Q:Type} (Bb:G->G->G) (Bd:Q->Q->Q) (R:G->Q)
   (hR:Ql Bb Bd R) (n:Nat) (i:Fin (n+2)) (g:Fin (n+1)->G) :
   (λ k=>R (Qb Bb n i g k))=Qb Bd n i (λ k=>R (g k)):=by
 funext k; unfold Qb
 repeat' split
 all_goals first | rfl | exact hR _ _
lemma Z5 {G Q M:Type} (Bb:G->G->G) (Bd:Q->Q->Q) (R:G->Q)
   (zM:M) (addM:M->M->M) (Be:M->M) (hR:Ql Bb Bd R)
   (n:Nat) (α:Qe Q M n) (g:Fin (n+1)->G) :
   Qa Bb zM addM Be n (Qf R n α) g =
     Qf R (n+1) (Qa Bd zM addM Be n α) g:=by
 unfold Qa Qf; congr 1; funext i; rw [Z24 Bb Bd R hR n i g]
lemma part1b {G Q:Type} (Bb:G->G->G) (Bd:Q->Q->Q) (R:G->Q)
   {M:Type} (zM:M) (addM:M->M->M) (Be:M->M) (hR:Ql Bb Bd R) :
   (∀ (n:Nat) (α:Qe Q M n) (g:Fin (n+1)->G),
      Qa Bb zM addM Be n (Qf R n α) g =
      Qf R (n+1) (Qa Bd zM addM Be n α) g) ∧
   (∀ (n:Nat) (α:Qe Q M n),
      Qk Bd zM addM Be n α->Qk Bb zM addM Be n (Qf R n α)) ∧
   (∀ (n:Nat) (α:Qe Q M n),
      Qj Bd zM addM Be n α->Qj Bb zM addM Be n (Qf R n α)):=by
 refine ⟨λ n α g=>Z5 Bb Bd R zM addM Be hR n α g,λ n α hα g => ?_,?_⟩
 . rw [Z5 Bb Bd R zM addM Be hR]
   exact hα _
 . intro n α hα
   cases n with
   | zero=>intro g; exact hα _
   | succ k =>
     obtain ⟨c,hc⟩:=hα; refine ⟨Qf R k c,λ g => ?_⟩
     rw [Z5 Bb Bd R zM addM Be hR]; exact hc _
section CupGen
variable {A B M:Type} [Lean.Grind.IntModule A] [Lean.Grind.IntModule B] [Lean.Grind.IntModule M]
lemma Z7 {G:Type} (Bb:G->G->G) (Bc:A->B->M)
   (hb:∀ a1 a2 b,Bc (a1+a2) b=Bc a1 b+Bc a2 b)
   (hd:∀ a b1 b2,Bc a (b1+b2)=Bc a b1+Bc a b2)
   (p q:Nat) (α:Qe G A p) (β:Qe G B q)
   (hα:∀ g,Qa Bb (0:A) (λ a b=>a+b) (λ x => -x) p α g=0)
   (hβ:∀ g,Qa Bb (0:B) (λ a b=>a+b) (λ x => -x) q β g=0)
   (g:Fin (p+q+1)->G) :
   Qa Bb (0:M) (λ a b=>a+b) (λ x => -x) (p+q) (Qg Bc p q α β) g=0:=by
 rw [Z19 Bb Bc hb hd]; unfold Qg; rw [hα,hβ,Z4 Bc hb,Z3 Bc hd,Z25]
 grind
lemma Z32 {G:Type} (Bb:G->G->G) (Bc:A->B->M)
   (hb:∀ a1 a2 b,Bc (a1+a2) b=Bc a1 b+Bc a2 b)
   (hd:∀ a b1 b2,Bc a (b1+b2)=Bc a b1+Bc a b2)
   (D:Nat) (c:Qe G A D) (a:Qe G A (D+1)) (β:Qe G B 1)
   (hc:∀ g,Qa Bb (0:A) (λ a b=>a+b) (λ x => -x) D c g=a g)
   (hβ:∀ g,Qa Bb (0:B) (λ a b=>a+b) (λ x => -x) 1 β g=0)
   (g:Fin (D+1+1)->G) :
   Qa Bb (0:M) (λ a b=>a+b) (λ x => -x) (D+1) (Qg Bc D 1 c β) g =
     Qg Bc (D+1) 1 a β g:=by
 rw [Z19 Bb Bc hb hd]; unfold Qg; rw [hβ,Z3 Bc hd,Z25,hc]; have h0:∀ x:M,x+0=x:=λ x=>by grind
 rw [h0]
 try rfl
end CupGen
section Lift
variable {A B M:Type} [Lean.Grind.IntModule A] [Lean.Grind.IntModule B] [Lean.Grind.IntModule M]
lemma lift_same {G Q:Type} (Bb:G->G->G) (Bd:Q->Q->Q) (R:G->Q)
   (hR:Ql Bb Bd R) (Bc:A->B->M)
   (hb:∀ a1 a2 b,Bc (a1+a2) b=Bc a1 b+Bc a2 b)
   (hd:∀ a b1 b2,Bc a (b1+b2)=Bc a b1+Bc a b2)
   (D:Nat) (α:Qe Q A (D+1)) (β:Qe Q B 1)
   (hα:Qk Bd (0:A) (λ a b=>a+b) (λ x => -x) (D+1) α)
   (hβ:Qk Bd (0:B) (λ a b=>a+b) (λ x => -x) 1 β)
   (hg:Qj Bb (0:A) (λ a b=>a+b) (λ x => -x) (D+1) (Qf R (D+1) α)) :
   Qk Bd (0:M) (λ a b=>a+b) (λ x => -x) (D+1+1) (Qg Bc (D+1) 1 α β) ∧
   Qj Bb (0:M) (λ a b=>a+b) (λ x => -x) (D+1+1)
     (Qf R (D+1+1) (Qg Bc (D+1) 1 α β)):=by
 refine ⟨λ g=>Z7 Bd Bc hb hd (D+1) 1 α β hα hβ g,?_⟩
 obtain ⟨c,hc⟩:=hg; refine ⟨Qg Bc D 1 c (Qf R 1 β),λ g => ?_⟩
 rw [Z32 Bb Bc hb hd D c (Qf R (D+1) α) (Qf R 1 β) hc
   (λ h=>by rw [Z5 Bb Bd R _ _ _ hR]; exact hβ _) g]
 rfl
lemma lift_prod {G Q G0 Q0:Type} (Bb:G->G->G) (Bd:Q->Q->Q)
   (Bg:G0->G0->G0) (Bf:Q0->Q0->Q0) (R:G->Q) (R0:G0->Q0)
   (hR:Ql Bb Bd R) (ho:Ql Bg Bf R0) (Bc:A->B->M)
   (hb:∀ a1 a2 b,Bc (a1+a2) b=Bc a1 b+Bc a2 b)
   (hd:∀ a b1 b2,Bc a (b1+b2)=Bc a b1+Bc a b2)
   (D:Nat) (α:Qe Q A (D+1)) (β:Qe Q0 B 1)
   (hα:Qk Bd (0:A) (λ a b=>a+b) (λ x => -x) (D+1) α)
   (hβ:Qk Bf (0:B) (λ a b=>a+b) (λ x => -x) 1 β)
   (hg:Qj Bb (0:A) (λ a b=>a+b) (λ x => -x) (D+1) (Qf R (D+1) α)) :
   Qk (Qo Bd Bf) (0:M) (λ a b=>a+b) (λ x => -x) (D+1+1)
     (Qg Bc (D+1) 1 (Qf Prod.fst (D+1) α) (Qf Prod.snd 1 β)) ∧
   Qj (Qo Bb Bg) (0:M) (λ a b=>a+b) (λ x => -x) (D+1+1)
     (Qf (prodHom R R0) (D+1+1)
       (Qg Bc (D+1) 1 (Qf Prod.fst (D+1) α) (Qf Prod.snd 1 β))):=by
 have hf:Ql (Qo Bd Bf) Bd Prod.fst:=λ _ _=>rfl
 have hs:Ql (Qo Bd Bf) Bf Prod.snd:=λ _ _=>rfl
 have hD:Ql (Qo Bb Bg) Bb Prod.fst:=λ _ _=>rfl
 have hE:Ql (Qo Bb Bg) Bg Prod.snd:=λ _ _=>rfl
 refine ⟨λ g=>Z7 (Qo Bd Bf) Bc hb hd (D+1) 1 _ _
   (λ h=>by rw [Z5 _ Bd Prod.fst _ _ _ hf]; exact hα _)
   (λ h=>by rw [Z5 _ Bf Prod.snd _ _ _ hs]; exact hβ _) g,?_⟩
 obtain ⟨c,hc⟩:=hg; refine ⟨Qg Bc D 1 (Qf Prod.fst D c) (Qf Prod.snd 1 (Qf R0 1 β)),λ g => ?_⟩
 rw [Z32 (Qo Bb Bg) Bc hb hd D (Qf Prod.fst D c)
   (Qf Prod.fst (D+1) (Qf R (D+1) α)) (Qf Prod.snd 1 (Qf R0 1 β))
   (λ h=>by rw [Z5 _ Bb Prod.fst _ _ _ hD]; exact hc _)
   (λ h=>by
     rw [Z5 _ Bg Prod.snd _ _ _ hE]; show Qa Bg (0:B) (λ a b=>a+b) (λ x => -x) 1 (Qf R0 1 β) _=0
     rw [Z5 Bg Bf R0 _ _ _ ho]
     exact hβ _) g]
 rfl
end Lift
structure RawAb where
  M:Type
  z:M
  add:M->M->M
  neg:M->M
  h:Qp M z add neg
section RawAbInst
variable (L:RawAb)
instance raZero:Zero L.M:=⟨L.z⟩
instance raAdd:Add L.M:=⟨L.add⟩
instance raNeg:Neg L.M:=⟨L.neg⟩
instance raSub:Sub L.M:=⟨λ a b=>L.add a (L.neg b)⟩
lemma Z23 (a:L.M):L.add a L.z=a:=by rw [L.h.2.1,L.h.2.2.1]
instance raACG:Lean.Grind.AddCommGroup L.M where
  add_zero:=Z23 L
  add_comm:=L.h.2.1
  add_assoc:=L.h.1
  neg_add_cancel:=L.h.2.2.2
  sub_eq_add_neg:=λ _ _=>rfl
def rns:Nat->L.M->L.M
 | 0,_=>0
 | n+1,a=>rns n a+a
lemma Z14 (a:L.M):∀ p q:Nat,rns L (p+q) a=rns L p a+rns L q a
 | p,0=>by show rns L p a=rns L p a+0; rw [Lean.Grind.AddCommMonoid.add_zero]
 | p,q+1=>by show rns L (p+q) a+a=rns L p a+(rns L q a+a); rw [Z14 a p q,Lean.Grind.AddCommMonoid.add_assoc]
lemma Z26 {x y w:L.M} (h:x+y=x+w):y=w:=by
 have e:∀ t:L.M,-x+(x+t)=t:=by
   intro t
   rw [<- Lean.Grind.AddCommMonoid.add_assoc,Lean.Grind.AddCommGroup.neg_add_cancel,
     Lean.Grind.AddCommMonoid.add_comm,Lean.Grind.AddCommMonoid.add_zero]
 rw [<- e y,h,e w]
lemma Z29 (x y:L.M):-(x+y) = -x + -y:=by
 apply Z26 L (x:=x+y)
 have e1:(x+y) + -(x+y)=0:=by rw [Lean.Grind.AddCommMonoid.add_comm,Lean.Grind.AddCommGroup.neg_add_cancel]
 have hF:y + -y=0:=by rw [Lean.Grind.AddCommMonoid.add_comm,Lean.Grind.AddCommGroup.neg_add_cancel]
 have hH:x + -x=0:=by rw [Lean.Grind.AddCommMonoid.add_comm,Lean.Grind.AddCommGroup.neg_add_cancel]
 have e2:(x+y)+(-x + -y)=0 :=
   calc (x+y)+(-x + -y)=x+(y+(-y + -x)):=by
         rw [Lean.Grind.AddCommMonoid.add_assoc,Lean.Grind.AddCommMonoid.add_comm (-x) (-y)]
     _=x+((y + -y) + -x):=by rw [<- Lean.Grind.AddCommMonoid.add_assoc y]
     _=0:=by rw [hF,Lean.Grind.AddCommMonoid.add_comm 0,Lean.Grind.AddCommMonoid.add_zero,hH]
 rw [e1,e2]
lemma Z10:-(0:L.M)=0:=by have:=Lean.Grind.AddCommGroup.neg_add_cancel (0:L.M); rw [Lean.Grind.AddCommMonoid.add_zero] at this; exact this
lemma Z39 {x y x' y':L.M} (h:x+y'=x'+y):x + -y=x' + -y':=by
 apply Z26 L (x:=y+y')
 have e1:(y+y')+(x + -y)=x+y':=by
   rw [Lean.Grind.AddCommMonoid.add_comm,Lean.Grind.AddCommMonoid.add_assoc,
     <- Lean.Grind.AddCommMonoid.add_assoc (-y),Lean.Grind.AddCommGroup.neg_add_cancel,
     Lean.Grind.AddCommMonoid.add_comm 0,Lean.Grind.AddCommMonoid.add_zero]
 have e2:(y+y')+(x' + -y')=x'+y:=by
   rw [Lean.Grind.AddCommMonoid.add_comm,Lean.Grind.AddCommMonoid.add_comm y y',
     Lean.Grind.AddCommMonoid.add_assoc,<- Lean.Grind.AddCommMonoid.add_assoc (-y'),
     Lean.Grind.AddCommGroup.neg_add_cancel,Lean.Grind.AddCommMonoid.add_comm 0,
     Lean.Grind.AddCommMonoid.add_zero]
 rw [e1,e2,h]
def rzs (k:Int) (a:L.M):L.M:=rns L k.toNat a + -(rns L (-k).toNat a)
instance raNS:SMul Nat L.M:=⟨λ n a=>rns L n a⟩
instance raZS:SMul Int L.M:=⟨λ k a=>rzs L k a⟩
instance raIM:Lean.Grind.IntModule L.M where
  zero_zsmul:=λ a=>by show rns L 0 a + -(rns L 0 a)=0; show (0:L.M) + -0=0; rw [Z10,Lean.Grind.AddCommMonoid.add_zero]
  one_zsmul:=λ a=>by
    show rns L 1 a + -(rns L 0 a)=a; show ((0:L.M)+a) + -0=a
    rw [Z10,Lean.Grind.AddCommMonoid.add_zero,Lean.Grind.AddCommMonoid.add_comm,
      Lean.Grind.AddCommMonoid.add_zero]
  add_zsmul:=λ n m a=>by
    show rzs L (n+m) a=rzs L n a+rzs L m a; unfold rzs
    have e:rzs L n a+rzs L m a =
        rns L (n.toNat+m.toNat) a + -(rns L ((-n).toNat+(-m).toNat) a):=by
      unfold rzs; rw [Z14,Z14,Z29]; rw [Lean.Grind.AddCommMonoid.add_assoc,Lean.Grind.AddCommMonoid.add_assoc]; congr 1
      rw [<- Lean.Grind.AddCommMonoid.add_assoc,Lean.Grind.AddCommMonoid.add_comm _ (rns L _ a),
        Lean.Grind.AddCommMonoid.add_assoc]
    unfold rzs at e; rw [e]; apply Z39; rw [<- Z14,<- Z14]; congr 1; omega
  zsmul_natCast_eq_nsmul:=λ n a=>by
    show rns L (n:Int).toNat a + -(rns L (-(n:Int)).toNat a)=rns L n a; have h1:(n:Int).toNat=n:=Int.toNat_natCast n
    have h2:(-(n:Int)).toNat=0:=by omega
    rw [h1,h2]; show rns L n a + -0=rns L n a; rw [Z10,Lean.Grind.AddCommMonoid.add_zero]
end RawAbInst
section Ext
variable {N:Type} [Lean.Grind.IntModule N]
def T2 {Q:Type} (a b:Q):Fin 2->Q:=λ i=>if i.1 == 0 then a else b
lemma Z17 {Q:Type} (Bd:Q->Q->Q) (e:Qe Q N 2)
   (he:Qk Bd (0:N) (λ a b=>a+b) (λ x => -x) 2 e) (a b c:Q) :
   e (T2 b c) + -e (T2 (Bd a b) c)+e (T2 a (Bd b c)) + -e (T2 a b)=0:=by
 have h:=he (λ i=>if i.1 == 0 then a else if i.1 == 1 then b else c)
 have f0:Qb Bd 2 ⟨0,by omega⟩ (λ i=>if i.1 == 0 then a else if i.1 == 1 then b else c) =
     T2 b c:=by
   funext j; obtain ⟨j,hj⟩:=j; rcases j with _ | _ | j <;> first | rfl | omega
 have f1:Qb Bd 2 ⟨1,by omega⟩ (λ i=>if i.1 == 0 then a else if i.1 == 1 then b else c) =
     T2 (Bd a b) c:=by
   funext j; obtain ⟨j,hj⟩:=j; rcases j with _ | _ | j <;> first | rfl | omega
 have f2:Qb Bd 2 ⟨2,by omega⟩ (λ i=>if i.1 == 0 then a else if i.1 == 1 then b else c) =
     T2 a (Bd b c):=by
   funext j; obtain ⟨j,hj⟩:=j; rcases j with _ | _ | j <;> first | rfl | omega
 have f3:Qb Bd 2 ⟨3,by omega⟩ (λ i=>if i.1 == 0 then a else if i.1 == 1 then b else c) =
     T2 a b:=by
   funext j; obtain ⟨j,hj⟩:=j; rcases j with _ | _ | j <;> first | rfl | omega
 have h':Qc (λ x:N => -x) 0 (e (Qb Bd 2 ⟨0,by omega⟩
       (λ i=>if i.1 == 0 then a else if i.1 == 1 then b else c))) +
     (Qc (λ x:N => -x) 1 (e (Qb Bd 2 ⟨1,by omega⟩
       (λ i=>if i.1 == 0 then a else if i.1 == 1 then b else c))) +
     (Qc (λ x:N => -x) 2 (e (Qb Bd 2 ⟨2,by omega⟩
       (λ i=>if i.1 == 0 then a else if i.1 == 1 then b else c))) +
     (Qc (λ x:N => -x) 3 (e (Qb Bd 2 ⟨3,by omega⟩
       (λ i=>if i.1 == 0 then a else if i.1 == 1 then b else c)))+0)))=0:=h
 rw [f0,f1,f2,f3] at h'; simp only [Qc] at h'
 grind
lemma ext_group {Q:Type} (eQ:Q) (Bd:Q->Q->Q) (Bj:Q->Q)
   (hQ:Qs Q eQ Bd Bj) (e:Qe Q N 2)
   (hn:Qu eQ Bd (0:N) (λ a b=>a+b) (λ x => -x) e) :
   Qs (N × Q) (0,eQ) (Qr Bd (λ a b=>a+b) e)
     (extInv Bj (λ a b=>a+b) (λ x => -x) e):=by
 obtain ⟨hc,hl,hr⟩:=hn; have hq:∀ q,e (T2 eQ q)=0:=hl; have ht:∀ q,e (T2 q eQ)=0:=hr
 have hv:∀ q,e (T2 (Bj q) q)=e (T2 q (Bj q)):=by
   intro q; have h:=Z17 Bd e hc q (Bj q) q; rw [hQ.2.2.2.2 q,hQ.2.2.2.1 q,hq,ht] at h
   grind
 refine ⟨?_,?_,?_,?_,?_⟩
 . intro x y w
   obtain ⟨x1,x2⟩:=x; obtain ⟨y1,y2⟩:=y; obtain ⟨w1,w2⟩:=w; have h:=Z17 Bd e hc x2 y2 w2; refine Prod.ext ?_ ?_
   . show x1+y1+e (T2 x2 y2)+w1+e (T2 (Bd x2 y2) w2) =
       x1+(y1+w1+e (T2 y2 w2))+e (T2 x2 (Bd y2 w2))
     grind
   . exact hQ.1 x2 y2 w2
 . intro x
   obtain ⟨x1,x2⟩:=x; refine Prod.ext ?_ ?_
   . show 0+x1+e (T2 eQ x2)=x1
     rw [hq]
     grind
   . exact hQ.2.1 x2
 . intro x
   obtain ⟨x1,x2⟩:=x; refine Prod.ext ?_ ?_
   . show x1+0+e (T2 x2 eQ)=x1
     rw [ht]
     grind
   . exact hQ.2.2.1 x2
 . intro x
   obtain ⟨x1,x2⟩:=x; refine Prod.ext ?_ ?_
   . show -x1 + -e (T2 x2 (Bj x2))+x1+e (T2 (Bj x2) x2)=0
     rw [hv]
     grind
   . exact hQ.2.2.2.1 x2
 . intro x
   obtain ⟨x1,x2⟩:=x; refine Prod.ext ?_ ?_
   . show x1+(-x1 + -e (T2 x2 (Bj x2)))+e (T2 x2 (Bj x2))=0
     grind
   . exact hQ.2.2.2.2 x2
def secC {Q:Type}:Qe (N × Q) N 1:=λ t => -(t ⟨0,by omega⟩).1
lemma ext_cob {Q:Type} (Bd:Q->Q->Q) (e:Qe Q N 2) (g:Fin 2->N × Q) :
   Qa (Qr Bd (λ a b=>a+b) e) (0:N) (λ a b=>a+b) (λ x => -x) 1
     secC g=Qf Prod.snd 2 e g:=by
 have h1:Qa (Qr Bd (λ a b=>a+b) e) (0:N) (λ a b=>a+b) (λ x => -x) 1
     secC g = -(g ⟨1,by omega⟩).1+(-(-((g ⟨0,by omega⟩).1+(g ⟨1,by omega⟩).1 +
       e (T2 (g ⟨0,by omega⟩).2 (g ⟨1,by omega⟩).2)))+(-(g ⟨0,by omega⟩).1+0)):=rfl
 have h2:Qf Prod.snd 2 e g=e (T2 (g ⟨0,by omega⟩).2 (g ⟨1,by omega⟩).2):=by
   show e (λ i=>(g i).2)=_
   congr 1; funext j; obtain ⟨j,hj⟩:=j; rcases j with _ | _ | j
   . rfl
   . rfl
   . omega
 rw [h1,h2]
 grind
end Ext
section LHS
variable (N M:Type) [Lean.Grind.IntModule N] [Lean.Grind.IntModule M]
def Z13:RawAb where
  M:=AbHom (λ a b:N=>a+b) (λ a b:M=>a+b)
  z:=⟨λ _=>0,λ _ _=>by grind⟩
  add:=λ h1 h2=>⟨λ n=>h1.1 n+h2.1 n,λ a b=>by
    have e1:h1.1 (a+b)=h1.1 a+h1.1 b:=h1.2 a b; have e2:h2.1 (a+b)=h2.1 a+h2.1 b:=h2.2 a b
    show h1.1 (a+b)+h2.1 (a+b)=(h1.1 a+h2.1 a)+(h1.1 b+h2.1 b); rw [e1,e2]
    grind⟩
  neg:=λ h=>⟨λ n => -(h.1 n),λ a b=>by
    have e1:h.1 (a+b)=h.1 a+h.1 b:=h.2 a b; show -(h.1 (a+b)) = -(h.1 a) + -(h.1 b); rw [e1]
    grind⟩
  h:=⟨λ _ _ _=>Subtype.ext (funext λ _=>by grind),
    λ _ _=>Subtype.ext (funext λ _=>by grind),
    λ _=>Subtype.ext (funext λ _=>by grind),
    λ _=>Subtype.ext (funext λ _=>by grind)⟩
lemma Z44:∀ {m:Nat} (f:Fin m->(Z13 N M).M) (n:N),
   (Qd (0:(Z13 N M).M) (λ a b=>a+b) f).1 n =
     Qd (0:M) (λ a b=>a+b) (λ i=>(f i).1 n)
 | 0,_,_=>rfl
 | m+1,f,n=>by
   rw [Z6,Z6]; show (f ⟨0,_⟩).1 n+(Qd (0:(Z13 N M).M) (λ a b=>a+b) _).1 n=_
   rw [Z44]
lemma Z54 (k:Nat) (h:(Z13 N M).M) (n:N) :
   (Qc (λ x:(Z13 N M).M => -x) k h).1 n=Qc (λ x:M => -x) k (h.1 n):=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw [Z2,Z2,<- ih]; rfl
lemma Z45 {Q:Type} (Bd:Q->Q->Q) (k:Nat) (φ:Qe Q (Z13 N M).M k)
   (g:Fin (k+1)->Q) (n:N) :
   (Qa Bd (0:(Z13 N M).M) (λ a b=>a+b) (λ x => -x) k φ g).1 n =
     Qa Bd (0:M) (λ a b=>a+b) (λ x => -x) k (λ t=>(φ t).1 n) g:=by
 unfold Qa; rw [Z44]; apply Z1; intro i; rw [Z54]
end LHS
lemma Z41 {G M:Type} [Lean.Grind.IntModule M] (Bb:G->G->G) (n k:Nat)
   (X:Qe G M n) (h:Fin (n+1)->G) :
   Qa Bb (0:M) (λ a b=>a+b) (λ x => -x) n
     (λ g=>Qc (λ x:M => -x) k (X g)) h =
     Qc (λ x:M => -x) k (Qa Bb (0:M) (λ a b=>a+b) (λ x => -x) n X h):=by
 unfold Qa; rw [Z35]; apply Z1; intro i; rw [Z28,Z28,Nat.add_comm]
lemma Z34 {M:Type} [Lean.Grind.IntModule M] (k:Nat) (x:M) :
   Qc (λ x:M => -x) k (Qc (λ x:M => -x) k x)=x:=by
 rw [Z28]; unfold Qc; have h:(k+k) % 2=0:=by omega
 simp [h]
section LHS2
variable {N M:Type} [Lean.Grind.IntModule N] [Lean.Grind.IntModule M]
lemma lhs_part {Q:Type} (eQ:Q) (Bd:Q->Q->Q) (e:Qe Q N 2)
   (hn:Qu eQ Bd (0:N) (λ a b=>a+b) (λ x => -x) e)
   (k:Nat) (φ:Qe Q (Z13 N M).M k)
   (hφ:∀ g n,Qa Bd (0:M) (λ a b=>a+b) (λ x => -x) k (λ t=>(φ t).1 n) g=0) :
   Qk Bd (0:M) (λ a b=>a+b) (λ x => -x) (k+2)
     (lhsD2 (addN:=λ a b:N=>a+b) (addM:=λ a b:M=>a+b) e k φ) ∧
   Qj (Qr Bd (λ a b=>a+b) e) (0:M) (λ a b=>a+b) (λ x => -x) (k+2)
     (Qf Prod.snd (k+2) (lhsD2 (addN:=λ a b:N=>a+b) (addM:=λ a b:M=>a+b) e k φ)):=by
 have hb:∀ (h1 h2:(Z13 N M).M) (n:N),
     Qm (addN:=λ a b:N=>a+b) (addM:=λ a b:M=>a+b) (h1+h2) n =
       Qm (addN:=λ a b:N=>a+b) (addM:=λ a b:M=>a+b) h1 n +
       Qm (addN:=λ a b:N=>a+b) (addM:=λ a b:M=>a+b) h2 n :=
   λ _ _ _=>rfl
 have hd:∀ (h:(Z13 N M).M) (n1 n2:N),
     Qm (addN:=λ a b:N=>a+b) (addM:=λ a b:M=>a+b) h (n1+n2) =
       Qm (addN:=λ a b:N=>a+b) (addM:=λ a b:M=>a+b) h n1 +
       Qm (addN:=λ a b:N=>a+b) (addM:=λ a b:M=>a+b) h n2 :=
   λ h n1 n2=>h.2 n1 n2
 have hα:∀ g,Qa Bd (0:(Z13 N M).M) (λ a b=>a+b) (λ x => -x) k φ g=0:=by intro g; apply Subtype.ext; funext n; rw [Z45]; exact hφ g n
 refine ⟨λ g=>Z7 Bd _ hb hd k 2 φ e hα hn.1 g,?_⟩
 refine ⟨λ g=>Qc (λ x:M => -x) k
   (Qg (Qm (addN:=λ a b:N=>a+b) (addM:=λ a b:M=>a+b)) k 1
     (Qf Prod.snd k φ) secC g),λ g => ?_⟩
 have hz:∀ x,Qa (Qr Bd (λ a b=>a+b) e) (0:(Z13 N M).M)
     (λ a b=>a+b) (λ x => -x) k (Qf Prod.snd k φ) x=0:=by
   intro x; rw [Z5 (Qr Bd (λ a b=>a+b) e) Bd Prod.snd _ _ _ (λ _ _=>rfl)]
   exact hα _
 rw [Z41]
 refine Eq.trans (congrArg (Qc (λ x:M => -x) k)
   (Z19 (Qr Bd (λ a b=>a+b) e) _ hb hd k 1 (Qf Prod.snd k φ) secC g)) ?_
 unfold Qg; rw [hz,ext_cob,Z4 _ hb]; have h0:∀ x:M,0+x=x:=λ x=>by grind
 rw [h0,Z34]; rfl
end LHS2
def T1 {Q:Type} (a:Q):Fin 1->Q:=λ _=>a
def t3 {Q:Type} (a b d:Q):Fin 3->Q:=λ i=>if i.1 == 0 then a else if i.1 == 1 then b else d
lemma Z52 {Q:Type} (g:Fin 1->Q):g=T1 (g ⟨0,by omega⟩):=by
  funext j; obtain ⟨j,hj⟩:=j; rcases j with _ | j
  . rfl
  . omega
lemma Z40 {Q:Type} (g:Fin 2->Q):g=T2 (g ⟨0,by omega⟩) (g ⟨1,by omega⟩):=by
  funext j; obtain ⟨j,hj⟩:=j; rcases j with _ | _ | j
  . rfl
  . rfl
  . omega
lemma Z56 {Q:Type} (g:Fin 3->Q) :
   g=t3 (g ⟨0,by omega⟩) (g ⟨1,by omega⟩) (g ⟨2,by omega⟩):=by
 funext j; obtain ⟨j,hj⟩:=j; rcases j with _ | _ | _ | j
 . rfl
 . rfl
 . rfl
 . omega
lemma Z37 {Q:Type} (Bh:Q->Q->Q) (c:Qe Q Bool 1) (a b:Q) :
   Qa Bh false Qn id 1 c (T2 a b) =
     xor (c (T1 b)) (xor (c (T1 (Bh a b))) (xor (c (T1 a)) false)):=by
 have h0:Qb Bh 1 ⟨0,by omega⟩ (T2 a b)=T1 b:=by rw [Z52 (Qb Bh 1 ⟨0,by omega⟩ (T2 a b))]; rfl
 have h1:Qb Bh 1 ⟨1,by omega⟩ (T2 a b)=T1 (Bh a b):=by rw [Z52 (Qb Bh 1 ⟨1,by omega⟩ (T2 a b))]; rfl
 have h2:Qb Bh 1 ⟨2,by omega⟩ (T2 a b)=T1 a:=by rw [Z52 (Qb Bh 1 ⟨2,by omega⟩ (T2 a b))]; rfl
 have e:Qa Bh false Qn id 1 c (T2 a b) =
     xor (c (Qb Bh 1 ⟨0,by omega⟩ (T2 a b))) (xor (c (Qb Bh 1 ⟨1,by omega⟩ (T2 a b)))
       (xor (c (Qb Bh 1 ⟨2,by omega⟩ (T2 a b))) false)):=rfl
 rw [e,h0,h1,h2]
lemma Z21 {Q:Type} (Bh:Q->Q->Q) (c:Qe Q Bool 2) (a b d:Q) :
   Qa Bh false Qn id 2 c (t3 a b d) =
     xor (c (T2 b d)) (xor (c (T2 (Bh a b) d)) (xor (c (T2 a (Bh b d))) (xor (c (T2 a b)) false))):=by
 have h0:Qb Bh 2 ⟨0,by omega⟩ (t3 a b d)=T2 b d:=by rw [Z40 (Qb Bh 2 ⟨0,by omega⟩ (t3 a b d))]; rfl
 have h1:Qb Bh 2 ⟨1,by omega⟩ (t3 a b d)=T2 (Bh a b) d:=by rw [Z40 (Qb Bh 2 ⟨1,by omega⟩ (t3 a b d))]; rfl
 have h2:Qb Bh 2 ⟨2,by omega⟩ (t3 a b d)=T2 a (Bh b d):=by rw [Z40 (Qb Bh 2 ⟨2,by omega⟩ (t3 a b d))]; rfl
 have h3:Qb Bh 2 ⟨3,by omega⟩ (t3 a b d)=T2 a b:=by rw [Z40 (Qb Bh 2 ⟨3,by omega⟩ (t3 a b d))]; rfl
 have e:Qa Bh false Qn id 2 c (t3 a b d) =
     xor (c (Qb Bh 2 ⟨0,by omega⟩ (t3 a b d))) (xor (c (Qb Bh 2 ⟨1,by omega⟩ (t3 a b d)))
       (xor (c (Qb Bh 2 ⟨2,by omega⟩ (t3 a b d)))
         (xor (c (Qb Bh 2 ⟨3,by omega⟩ (t3 a b d))) false))):=rfl
 rw [e,h0,h1,h2,h3]
lemma Z42:Qp Bool false Qn id :=
 ⟨λ x y w=>by cases x <;> cases y <;> cases w <;> rfl,
   λ x y=>by cases x <;> cases y <;> rfl,
   λ x=>by cases x <;> rfl,
   λ x=>by cases x <;> rfl⟩
lemma Z53:Qs Bool false Qn id :=
 ⟨λ x y w=>by cases x <;> cases y <;> cases w <;> rfl,
   λ x=>by cases x <;> rfl,
   λ x=>by cases x <;> rfl,
   λ x=>by cases x <;> rfl,
   λ x=>by cases x <;> rfl⟩
def bRaw:RawAb:=⟨Bool,false,Qn,id,Z42⟩
lemma e2_cocycle:Qk Qn false Qn id 2 Qq:=by
 intro g; rw [Z56 g,Z21]
 generalize g ⟨0,by omega⟩=a
 generalize g ⟨1,by omega⟩=b
 generalize g ⟨2,by omega⟩=d
 cases a <;> cases b <;> cases d <;> rfl
lemma b1_cocycle:Qk Qn false Qn id 1 Qt:=by
 intro g; rw [Z40 g,Z37]
 generalize g ⟨0,by omega⟩=a
 generalize g ⟨1,by omega⟩=b
 cases a <;> cases b <;> rfl
lemma e2_not_cob:¬ Qj Qn false Qn id 2 Qq:=by
 rintro ⟨c,hc⟩
 have h0:xor (c (T1 false)) (xor (c (T1 false)) (xor (c (T1 false)) (false)))=false:=by have h:=hc (T2 false false); rw [Z37] at h; exact h
 have h1:xor (c (T1 true)) (xor (c (T1 false)) (xor (c (T1 true)) (false)))=true:=by have h:=hc (T2 true true); rw [Z37] at h; exact h
 generalize c (T1 false)=v0 at h0 h1
 generalize c (T1 true)=v1 at h0 h1
 revert h0 h1
 revert v0 v1
 decide
lemma a3_not_cob :
   ¬ Qj Qn false Qn id 3 (Qg (λ a b=>a && b) 2 1 Qq Qt):=by
 rintro ⟨c,hc⟩
 have h0:xor (c (T2 false true)) (xor (c (T2 false true)) (xor (c (T2 false true)) (xor (c (T2 false false)) (false))))=false:=by have h:=hc (t3 false false true); rw [Z21] at h; exact h
 have h1:xor (c (T2 false false)) (xor (c (T2 true false)) (xor (c (T2 true false)) (xor (c (T2 true false)) (false))))=false:=by have h:=hc (t3 true false false); rw [Z21] at h; exact h
 have h2:xor (c (T2 true true)) (xor (c (T2 false true)) (xor (c (T2 true false)) (xor (c (T2 true true)) (false))))=true:=by have h:=hc (t3 true true true); rw [Z21] at h; exact h
 generalize c (T2 false false)=v0 at h0 h1 h2
 generalize c (T2 false true)=v1 at h0 h1 h2
 generalize c (T2 true false)=v2 at h0 h1 h2
 generalize c (T2 true true)=v3 at h0 h1 h2
 revert h0 h1 h2
 revert v0 v1 v2 v3
 decide
lemma a3p_not_cob :
   ¬ Qj (Qo Qn Qn) false Qn id 3
     (Qg (λ a b=>a && b) 2 1
       (Qf (Prod.fst:Bool × Bool->Bool) 2 Qq)
       (Qf (Prod.snd:Bool × Bool->Bool) 1 Qt)):=by
 rintro ⟨c,hc⟩
 have h0:xor (c (T2 (false,false) (false,true))) (xor (c (T2 (false,false) (false,true))) (xor (c (T2 (false,false) (false,true))) (xor (c (T2 (false,false) (false,false))) (false))))=false:=by
   have h:=hc (t3 (false,false) (false,false) (false,true)); rw [Z21] at h; exact h
 have h1:xor (c (T2 (false,false) (false,false))) (xor (c (T2 (false,true) (false,false))) (xor (c (T2 (false,true) (false,false))) (xor (c (T2 (false,true) (false,false))) (false))))=false:=by
   have h:=hc (t3 (false,true) (false,false) (false,false)); rw [Z21] at h; exact h
 have h2:xor (c (T2 (true,false) (true,false))) (xor (c (T2 (true,true) (true,false))) (xor (c (T2 (false,true) (false,false))) (xor (c (T2 (false,true) (true,false))) (false))))=false:=by
   have h:=hc (t3 (false,true) (true,false) (true,false)); rw [Z21] at h; exact h
 have h3:xor (c (T2 (false,true) (true,false))) (xor (c (T2 (true,true) (true,false))) (xor (c (T2 (true,false) (true,true))) (xor (c (T2 (true,false) (false,true))) (false))))=false:=by
   have h:=hc (t3 (true,false) (false,true) (true,false)); rw [Z21] at h; exact h
 have h4:xor (c (T2 (true,false) (false,true))) (xor (c (T2 (false,false) (false,true))) (xor (c (T2 (true,false) (true,true))) (xor (c (T2 (true,false) (true,false))) (false))))=true:=by
   have h:=hc (t3 (true,false) (true,false) (false,true)); rw [Z21] at h; exact h
 generalize c (T2 (false,false) (false,false))=v0 at h0 h1 h2 h3 h4
 generalize c (T2 (false,false) (false,true))=v1 at h0 h1 h2 h3 h4
 generalize c (T2 (false,true) (false,false))=v2 at h0 h1 h2 h3 h4
 generalize c (T2 (false,true) (true,false))=v3 at h0 h1 h2 h3 h4
 generalize c (T2 (true,true) (true,false))=v4 at h0 h1 h2 h3 h4
 generalize c (T2 (true,false) (true,false))=v5 at h0 h1 h2 h3 h4
 generalize c (T2 (true,false) (false,true))=v6 at h0 h1 h2 h3 h4
 generalize c (T2 (true,false) (true,true))=v7 at h0 h1 h2 h3 h4
 revert h0 h1 h2 h3 h4
 revert v0 v1 v2 v3 v4 v5 v6 v7
 decide
lemma P1a:∀ (G:Type) (eG:G) (Bb:G->G->G) (Br:G->G)
   (M:Type) (zM:M) (addM:M->M->M) (Be:M->M),
   Qs G eG Bb Br->Qp M zM addM Be ->
   ∀ (n:Nat) (f:Qe G M n) (g:Fin (n+2)->G),
     Qa Bb zM addM Be (n+1) (Qa Bb zM addM Be n f) g=zM :=
 λ G _ Bb _ M zM addM Be hG hM n f g => @dd (RawAb.M ⟨M,zM,addM,Be,hM⟩) (raIM ⟨M,zM,addM,Be,hM⟩) G Bb hG.1 n f g
lemma P2a:∀ (G:Type) (eG:G) (Bb:G->G->G) (Br:G->G)
   (A B M:Type) (zA:A) (Bm:A->A->A) (Bp:A->A)
   (zB:B) (Bk:B->B->B) (Bn:B->B)
   (zM:M) (addM:M->M->M) (Be:M->M) (Bc:A->B->M),
   Qs G eG Bb Br->Qp A zA Bm Bp->Qp B zB Bk Bn ->
   Qp M zM addM Be->IsBilinearPairing Bm Bk addM Bc ->
   ∀ (p q:Nat) (α:Qe G A p) (β:Qe G B q) (g:Fin (p+q+1)->G),
     Qa Bb zM addM Be (p+q) (Qg Bc p q α β) g =
       addM (Qg Bc (p+1) q (Qa Bb zA Bm Bp p α) β
         (λ i=>g ⟨i.1,Nat.lt_of_lt_of_eq i.2 (Nat.add_right_comm p 1 q)⟩))
         (Qc Be p (Qg Bc p (q+1) α (Qa Bb zB Bk Bn q β) g)) :=
 λ G _ Bb _ A B M zA Bm Bp zB Bk Bn zM addM Be Bc _ hA hB hM hp p q α β g =>
   @Z19 (RawAb.M ⟨A,zA,Bm,Bp,hA⟩) (RawAb.M ⟨B,zB,Bk,Bn,hB⟩)
     (RawAb.M ⟨M,zM,addM,Be,hM⟩) (raIM ⟨A,zA,Bm,Bp,hA⟩)
     (raIM ⟨B,zB,Bk,Bn,hB⟩) (raIM ⟨M,zM,addM,Be,hM⟩) G Bb Bc hp.1 hp.2 p q α β g
end OMA.S_mo_262820.Proof
open OMA.S_mo_262820 in
theorem OMA.solution : type_of% @OMA.S_mo_262820.main := by
 refine ⟨OMA.S_mo_262820.Proof.P1a,?_,?_,OMA.S_mo_262820.Proof.P2a,?_,?_,?_,?_⟩
 . intro G Q Bb Bd R M zM addM Be hR
   exact OMA.S_mo_262820.Proof.part1b Bb Bd R zM addM Be hR
 . intro G H Q R1 R2 M n α g
   rfl
 . intro G Q eG Bb Br eQ Bd Bj R A B M zA Bm Bp zB Bk Bn zM addM Be Bc
     _ _ hR hA hB hM hp D α β hα hβ hg
   exact @OMA.S_mo_262820.Proof.lift_same (OMA.S_mo_262820.Proof.RawAb.M ⟨A,zA,Bm,Bp,hA⟩)
     (OMA.S_mo_262820.Proof.RawAb.M ⟨B,zB,Bk,Bn,hB⟩) (OMA.S_mo_262820.Proof.RawAb.M ⟨M,zM,addM,Be,hM⟩)
     (OMA.S_mo_262820.Proof.raIM ⟨A,zA,Bm,Bp,hA⟩)
     (OMA.S_mo_262820.Proof.raIM ⟨B,zB,Bk,Bn,hB⟩)
     (OMA.S_mo_262820.Proof.raIM ⟨M,zM,addM,Be,hM⟩)
     G Q Bb Bd R hR Bc hp.1 hp.2 D α β hα hβ hg
 . intro G Q G0 Q0 eG Bb Br eQ Bd Bj eG0 Bg invG0 eQ0 Bf invQ0 R R0
     A B M zA Bm Bp zB Bk Bn zM addM Be Bc _ _ _ _ hR ho hA hB hM hp D α β hα hβ hg
   exact @OMA.S_mo_262820.Proof.lift_prod (OMA.S_mo_262820.Proof.RawAb.M ⟨A,zA,Bm,Bp,hA⟩)
     (OMA.S_mo_262820.Proof.RawAb.M ⟨B,zB,Bk,Bn,hB⟩) (OMA.S_mo_262820.Proof.RawAb.M ⟨M,zM,addM,Be,hM⟩)
     (OMA.S_mo_262820.Proof.raIM ⟨A,zA,Bm,Bp,hA⟩)
     (OMA.S_mo_262820.Proof.raIM ⟨B,zB,Bk,Bn,hB⟩)
     (OMA.S_mo_262820.Proof.raIM ⟨M,zM,addM,Be,hM⟩)
     G Q G0 Q0 Bb Bd Bg Bf R R0 hR ho Bc hp.1 hp.2 D α β hα hβ hg
 . intro Q N M eQ Bd Bj zN addN negN zM addM Be e hQ hN hM hn
   refine ⟨@OMA.S_mo_262820.Proof.ext_group (OMA.S_mo_262820.Proof.RawAb.M ⟨N,zN,addN,negN,hN⟩)
       (OMA.S_mo_262820.Proof.raIM ⟨N,zN,addN,negN,hN⟩) Q eQ Bd Bj hQ e hn,
     λ _ _=>rfl,
     ⟨@OMA.S_mo_262820.Proof.secC (OMA.S_mo_262820.Proof.RawAb.M ⟨N,zN,addN,negN,hN⟩)
         (OMA.S_mo_262820.Proof.raIM ⟨N,zN,addN,negN,hN⟩) Q,
       λ g => @OMA.S_mo_262820.Proof.ext_cob (OMA.S_mo_262820.Proof.RawAb.M ⟨N,zN,addN,negN,hN⟩)
         (OMA.S_mo_262820.Proof.raIM ⟨N,zN,addN,negN,hN⟩) Q Bd e g⟩,
     λ k φ hφ => @OMA.S_mo_262820.Proof.lhs_part (OMA.S_mo_262820.Proof.RawAb.M ⟨N,zN,addN,negN,hN⟩)
         (OMA.S_mo_262820.Proof.RawAb.M ⟨M,zM,addM,Be,hM⟩)
         (OMA.S_mo_262820.Proof.raIM ⟨N,zN,addN,negN,hN⟩)
         (OMA.S_mo_262820.Proof.raIM ⟨M,zM,addM,Be,hM⟩) Q eQ Bd e hn k φ hφ⟩
 . intro Gmul α3 α3'
   have hg:IsCoboundary Gmul false z2Add id 2 (infMap Prod.snd 2 z2Cocycle2) :=
     ⟨@OMA.S_mo_262820.Proof.secC OMA.S_mo_262820.Proof.bRaw.M
         (OMA.S_mo_262820.Proof.raIM OMA.S_mo_262820.Proof.bRaw) Bool,
       λ g => @OMA.S_mo_262820.Proof.ext_cob OMA.S_mo_262820.Proof.bRaw.M
         (OMA.S_mo_262820.Proof.raIM OMA.S_mo_262820.Proof.bRaw) Bool z2Add z2Cocycle2 g⟩
   have hs:=@OMA.S_mo_262820.Proof.lift_same OMA.S_mo_262820.Proof.bRaw.M
     OMA.S_mo_262820.Proof.bRaw.M OMA.S_mo_262820.Proof.bRaw.M
     (OMA.S_mo_262820.Proof.raIM OMA.S_mo_262820.Proof.bRaw)
     (OMA.S_mo_262820.Proof.raIM OMA.S_mo_262820.Proof.bRaw)
     (OMA.S_mo_262820.Proof.raIM OMA.S_mo_262820.Proof.bRaw)
     (Bool × Bool) Bool Gmul z2Add Prod.snd (λ _ _=>rfl) (λ a b=>a && b)
     (λ a1 a2 b=>by cases a1 <;> cases a2 <;> cases b <;> rfl)
     (λ a b1 b2=>by cases a <;> cases b1 <;> cases b2 <;> rfl) 1
     z2Cocycle2 z2Cocycle1 OMA.S_mo_262820.Proof.e2_cocycle OMA.S_mo_262820.Proof.b1_cocycle hg
   have hp:=@OMA.S_mo_262820.Proof.lift_prod OMA.S_mo_262820.Proof.bRaw.M
     OMA.S_mo_262820.Proof.bRaw.M OMA.S_mo_262820.Proof.bRaw.M
     (OMA.S_mo_262820.Proof.raIM OMA.S_mo_262820.Proof.bRaw)
     (OMA.S_mo_262820.Proof.raIM OMA.S_mo_262820.Proof.bRaw)
     (OMA.S_mo_262820.Proof.raIM OMA.S_mo_262820.Proof.bRaw)
     (Bool × Bool) Bool Bool Bool Gmul z2Add z2Add z2Add Prod.snd id (λ _ _=>rfl) (λ _ _=>rfl)
     (λ a b=>a && b)
     (λ a1 a2 b=>by cases a1 <;> cases a2 <;> cases b <;> rfl)
     (λ a b1 b2=>by cases a <;> cases b1 <;> cases b2 <;> rfl) 1
     z2Cocycle2 z2Cocycle1 OMA.S_mo_262820.Proof.e2_cocycle OMA.S_mo_262820.Proof.b1_cocycle hg
   exact ⟨OMA.S_mo_262820.Proof.e2_cocycle,OMA.S_mo_262820.Proof.e2_not_cob,hg,hs.1,
     OMA.S_mo_262820.Proof.a3_not_cob,hs.2,hp.1,OMA.S_mo_262820.Proof.a3p_not_cob,hp.2⟩
