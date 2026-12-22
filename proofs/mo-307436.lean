import OMAStatements.S_mo_307436

namespace OMA.D142_307436
open OMA.S_mo_307436
open OMA.S_mo_307436 renaming iterOp → Qa,IsCommRing → Qb,rpow → Qc,vmlSmul → Qd,vmlAdd → Qe,casimirOp → Qf,vmlZero → Qg,geomSum → Qh,vmlNeg → Qi,vmlF → Qj,vmlCoeffSum → Qk,vmlK → Ql,vmlKInv → Qm,IsRModule → Qn,IsUqSl2Module → Qo,vmlE → Qp,Vml → Qq,IsIntegralDomain → Qr,vmlCoeff → Qs,IsUqSl2Hom → Qt
section Ring
variable {R:Type} {z o:R} {Bc:R->R->R} {Be:R->R} {Bb:R->R->R}
def Z54 (z o:R) (Bc:R->R->R):Nat->R
 | 0=>z
 | 1=>o
 | n+2=>Bc (Z54 z o Bc (n+1)) o
lemma Z57 (h:Qb R z o Bc Be Bb) (n:Nat) :
   Z54 z o Bc (n+1)=Bc (Z54 z o Bc n) o:=by
 cases n with
 | zero=>show o=Bc z o; rw[h.2.2.1]
 | succ n=>rfl
def Z76 (z o:R) (Bc:R->R->R) (Be:R->R):Int->R
 | Int.ofNat n=>Z54 z o Bc n
 | Int.negSucc n=>Be (Z54 z o Bc (n+1))
lemma Z9 (h:Qb R z o Bc Be Bb) (a:R):Bc a z=a:=by rw[h.2.1,h.2.2.1]
lemma Z6 (h:Qb R z o Bc Be Bb) (a:R):Bb a o=a:=by rw[h.2.2.2.2.2.1,h.2.2.2.2.2.2.1]
lemma Z18 (h:Qb R z o Bc Be Bb) {a b c:R}
   (e:Bc a b=Bc a c):b=c:=by
 have k:∀ t,Bc (Be a) (Bc a t)=t:=by intro t; rw[<- h.1,h.2.2.2.1,h.2.2.1]
 rw[<- k b,e,k c]
lemma Z8 (h:Qb R z o Bc Be Bb) (a:R):Bb a z=z:=by apply Z18 h (a:=Bb a z); rw[<- h.2.2.2.2.2.2.2,Z9 h,Z9 h]
lemma Z17 (h:Qb R z o Bc Be Bb) (a b c:R) :
   Bb (Bc a b) c=Bc (Bb a c) (Bb b c):=by
 rw[h.2.2.2.2.2.1,h.2.2.2.2.2.2.2,h.2.2.2.2.2.1 c a,h.2.2.2.2.2.1 c b]
lemma Z30 (h:Qb R z o Bc Be Bb) (a:R):Be (Be a)=a:=by apply Z18 h (a:=Be a); rw[h.2.1 (Be a) (Be (Be a)),h.2.2.2.1,h.2.2.2.1]
lemma Z16 (h:Qb R z o Bc Be Bb):Be z=z:=by apply Z18 h (a:=z); rw[h.2.1,h.2.2.2.1,Z9 h]
lemma Z24 (h:Qb R z o Bc Be Bb) (a b:R) :
   Bb (Be a) b=Be (Bb a b):=by
 apply Z18 h (a:=Bb a b); rw[<- Z17 h,h.2.1 a,h.2.2.2.1,h.2.1,h.2.2.2.1,h.2.2.2.2.2.1,Z8 h]
def Z3 (h:Qb R z o Bc Be Bb):Lean.Grind.CommRing R where
  add:=Bc
  mul:=Bb
  neg:=Be
  sub:=λ a b=>Bc a (Be b)
  natCast:=⟨Z54 z o Bc⟩
  ofNat:=λ n=>⟨Z54 z o Bc n⟩
  nsmul:=⟨λ n a=>Bb (Z54 z o Bc n) a⟩
  npow:=⟨λ a n=>Qc o Bb a n⟩
  intCast:=⟨Z76 z o Bc Be⟩
  zsmul:=⟨λ i a=>Bb (Z76 z o Bc Be i) a⟩
  add_zero:=Z9 h
  add_comm:=h.2.1
  add_assoc:=h.1
  mul_assoc:=h.2.2.2.2.1
  mul_one:=Z6 h
  one_mul:=λ a=>by show Bb o a=a; exact h.2.2.2.2.2.2.1 a
  left_distrib:=h.2.2.2.2.2.2.2
  right_distrib:=Z17 h
  zero_mul:=λ a=>by show Bb z a=z; rw[h.2.2.2.2.2.1]; exact Z8 h a
  mul_zero:=Z8 h
  pow_zero:=λ _=>rfl
  pow_succ:=λ _ _=>rfl
  ofNat_succ:=λ n=>Z57 h n
  neg_add_cancel:=h.2.2.2.1
  sub_eq_add_neg:=λ _ _=>rfl
  neg_zsmul:=λ i a=>by
   show Bb (Z76 z o Bc Be (-i)) a=Be (Bb (Z76 z o Bc Be i) a); rw[<- Z24 h]; congr 1; rcases i with n|n
   . cases n with
     | zero=>exact (Z16 h).symm
     | succ n=>rfl
   . show Z54 z o Bc (n+1)=Be (Be (Z54 z o Bc (n+1))); rw[Z30 h]
  intCast_neg:=λ i=>by
   show Z76 z o Bc Be (-i)=Be (Z76 z o Bc Be i); rcases i with n|n
   . cases n with
     | zero=>exact (Z16 h).symm
     | succ n=>rfl
   . show Z54 z o Bc (n+1)=Be (Be (Z54 z o Bc (n+1))); rw[Z30 h]
  mul_comm:=h.2.2.2.2.2.1
lemma Z7 (h:Qb R z o Bc Be Bb) :
   (∀ a b:R,Bc a b=(letI:=Z3 h; a+b)) ∧
   (∀ a b:R,Bb a b=(letI:=Z3 h; a*b)) ∧
   (∀ a:R,Be a=(letI:=Z3 h; -a)) ∧
   o=(letI:=Z3 h; (1:R)) ∧ z=(letI:=Z3 h; (0:R)) :=
 ⟨λ _ _=>rfl,λ _ _=>rfl,λ _=>rfl,rfl,rfl⟩
variable {V:Type} {zV:V} {Bh:V->V->V} {Bm:V->V} {Bf:R->V->V}
lemma Z11 (B:Qn R o Bc Bb V zV Bh Bm Bf) (u:V) :
   Bh u zV=u:=by
 rw[B.2.1,B.2.2.1]
lemma Z26 (B:Qn R o Bc Bb V zV Bh Bm Bf) {a b c:V}
   (e:Bh a b=Bh a c):b=c:=by
 have k:∀ t,Bh (Bm a) (Bh a t)=t:=by intro t; rw[<- B.1,B.2.2.2.1,B.2.2.1]
 rw[<- k b,e,k c]
lemma Z10 (h:Qb R z o Bc Be Bb)
   (B:Qn R o Bc Bb V zV Bh Bm Bf) (u:V):Bf z u=zV:=by
 apply Z26 B (a:=Bf z u); rw[<- B.2.2.2.2.2.1,h.2.2.1,Z11 B]
lemma Z67 {a b:R} (e:a=b) (u:V):Bf a u=Bf b u:=by rw[e]
end Ring
lemma part2 :
   ∀ (R V1 V2:Type) (z o:R) (Bc:R->R->R) (Be:R->R) (Bb:R->R->R)
      (Cg:V1) (Cb:V1->V1->V1) (Cd:V1->V1) (Bw:R->V1->V1)
      (zV2:V2) (Bz:V2->V2->V2) (Cc:V2->V2) (Br:R->V2->V2)
      (Z1:V1->V1) (Z2:V2->V2) (Bv:V1->V2) (Bu Bp:R),
      Qr R z o Bc Be Bb ->
      Qn R o Bc Bb V1 Cg Cb Cd Bw ->
      Qn R o Bc Bb V2 zV2 Bz Cc Br ->
      IsRLinear Cb Bw Bz Br Bv ->
      (∀ v,Bv (Z1 v)=Z2 (Bv v)) ->
      (∀ v,Z1 v=Bw Bu v) ->
      (∀ v,Z2 v=Br Bp v) ->
      Bu ≠ Bp ->
      (∀ (c:R) (w:V2),Br c w=zV2->c=z ∨ w=zV2) ->
      ∀ v,Bv v=zV2:=by
 intro R V1 V2 z o Bc Be Bb Cg Cb Cd Bw zV2 Bz Cc Br Z1 Z2 Bv
   Bu Bp hD _ hV2 hy hZ hZ1 hZ2 hw htor v
 have h:=hD.1; have e1:Br Bu (Bv v)=Br Bp (Bv v):=by rw[<- hy.2,<- hZ1,hZ,hZ2]
 have e2:Br (Bc Bu (Be Bp)) (Bv v)=zV2:=by
  rw[hV2.2.2.2.2.2.1,e1,<- hV2.2.2.2.2.2.1]; have:Bc Bp (Be Bp)=z:=by rw[h.2.1]; exact h.2.2.2.1 Bp
  rw[this]; exact Z10 h hV2 _
 rcases htor _ _ e2 with e|e
 . exfalso; apply hw; letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; simp only[G,H,I] at e
   grind
 . exact e
section Scal
variable {R:Type} {z o:R} {Bc:R->R->R} {Be:R->R} {Bb:R->R->R}
lemma Z48 (h:Qb R z o Bc Be Bb) (n:Nat):Qc o Bb o n=o:=by
 induction n with
 | zero=>rfl
 | succ n ih=>show Bb (Qc o Bb o n) o=o; rw[ih,Z6 h]
lemma Z49 (h:Qb R z o Bc Be Bb) (x y:R) (n:Nat) :
   Bb (Qc o Bb x n) (Qc o Bb y n)=Qc o Bb (Bb x y) n:=by
 induction n with
 | zero=>show Bb o o=o; exact Z6 h o
 | succ n ih =>
   show Bb (Bb (Qc o Bb x n) x) (Bb (Qc o Bb y n) y) =
     Bb (Qc o Bb (Bb x y) n) (Bb x y)
   rw[<- ih]; letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; simp only[D]
   grind
lemma Z19 (h:Qb R z o Bc Be Bb) {x y:R} (hA:Bb x y=o)
   (n:Nat):Bb (Qc o Bb x n) (Qc o Bb y n)=o:=by
 rw[Z49 h,hA,Z48 h]
lemma Z66 (h:Qb R z o Bc Be Bb) (x:R) (a b:Nat) :
   Qc o Bb x (a+b)=Bb (Qc o Bb x a) (Qc o Bb x b):=by
 induction b with
 | zero=>show Qc o Bb x a=Bb (Qc o Bb x a) o; rw[Z6 h]
 | succ b ih=>show Bb (Qc o Bb x (a+b)) x=Bb (Qc o Bb x a) (Bb (Qc o Bb x b) x); rw[ih,h.2.2.2.2.1]
lemma Z53 (h:Qb R z o Bc Be Bb) (x:R) (n:Nat) :
   Bc o (Bb x (Qh z o Bc Bb x n))=Qh z o Bc Bb x (n+1):=by
 letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h
 induction n with
 | zero=>show Bc o (Bb x z)=Bc z o; simp only[G,D,J,I]; grind
 | succ n ih =>
   show Bc o (Bb x (Bc (Qh z o Bc Bb x n) (Qc o Bb x n))) =
     Bc (Qh z o Bc Bb x (n+1)) (Bb (Qc o Bb x n) x)
   rw[<- ih]; simp only[G,D,J]
   grind
lemma Z39 (h:Qb R z o Bc Be Bb) {x y:R} (hA:Bb x y=o)
   (n:Nat):Bb (Qc o Bb x n) (Qh z o Bc Bb y (n+1)) =
     Qh z o Bc Bb x (n+1):=by
 have h9:=Z19 h hA; letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h
 induction n with
 | zero=>show Bb o (Bc z o)=Bc z o; simp only[G,D,J,I]; grind
 | succ n ih =>
   rw[<- Z53 h x (n+1),<- ih]
   show Bb (Bb (Qc o Bb x n) x)
       (Bc (Qh z o Bc Bb y (n+1)) (Bb (Qc o Bb y n) y)) =
     Bc o (Bb x (Bb (Qc o Bb x n) (Qh z o Bc Bb y (n+1))))
   have k:=h9 n; simp only[G,D,J] at *
   grind
lemma Z33 (h:Qb R z o Bc Be Bb) (m l:Nat) :
   Qn R o Bc Bb (Qq R m l) (Qg z m l) (Qe Bc) (Qi Be)
     (Qd Bb):=by
 letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩<;>intros<;>funext r j <;>
   simp only[Qe,Qd,Qi,Qg,G,D,H,J,I]<;>grind
lemma Z81 (h:Qb R z o Bc Be Bb) (q Bd Bk Bg:R) (k:Nat) :
   Qk z o Bc Be Bb q Bd Bk Bg k =
     Bc (Bb Bk (Qh z o Bc Bb (Bb Bd Bd) k))
       (Be (Bb Bg (Qh z o Bc Bb (Bb q q) k))):=by
 letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h
 induction k with
 | zero=>show z=Bc (Bb Bk z) (Be (Bb Bg z)); simp only[G,D,H,I]; grind
 | succ k ih =>
   show Bc (Qk z o Bc Be Bb q Bd Bk Bg k) _ =
     Bc (Bb Bk (Bc (Qh z o Bc Bb (Bb Bd Bd) k) _))
       (Be (Bb Bg (Bc (Qh z o Bc Bb (Bb q q) k) _)))
   rw[ih]; simp only[G,D,H]
   grind
lemma Z71 (h:Qb R z o Bc Be Bb) {q Bd Bk Bg:R} {l:Nat}
   (M:Bb q Bd=o) (A:0 < l)
   (hB:Qh z o Bc Bb (Bb q q) l=z) :
   Qk z o Bc Be Bb q Bd Bk Bg l=z:=by
 have hA:Bb (Bb q q) (Bb Bd Bd)=o:=by
  letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; simp only[D,J] at *
  grind
 have hC:Bb (Bb Bd Bd) (Bb q q)=o:=by rw[h.2.2.2.2.2.1]; exact hA
 obtain ⟨n,rfl⟩:∃ n,l=n+1:=⟨l-1,by omega⟩
 have k1:=Z39 h hA n; have k2:=Z19 h hC n; rw[Z81 h]; rw[hB] at k1; letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; rw[hB]
 simp only[G,D,H,J,I] at *
 grind
lemma Z64 (q Bd d Bk Bg:R) {m l:Nat} (v:Qq R m l) (r:Fin m) (j:Fin l)
   (L:j.1+1 < l) :
   Qp z o Bc Be Bb q Bd d Bk Bg v r j =
     Bb (Qs z o Bc Be Bb q Bd d Bk Bg (j.1+1)) (v r ⟨j.1+1,L⟩):=by
 simp only[Qp,L,dif_pos]
lemma Z21 (q Bd d Bk Bg:R) {m l:Nat} (v:Qq R m l) (r:Fin m) (j:Fin l)
   (L:¬ j.1+1 < l) :
   Qp z o Bc Be Bb q Bd d Bk Bg v r j=z:=by
 simp only[Qp,L,dif_neg,not_false_eq_true]
lemma Z13 (a:R) {m l:Nat} (A:0 < l) (v:Qq R m l) (r:Fin m) (j:Fin l)
   (k:Nat) (N:j.1=k+1) :
   Qj z Bc Bb a A v r j=v r ⟨k,by omega⟩:=by
 have hw:j.1 ≠ 0:=by omega
 simp only[Qj,hw,if_false]; congr 2; omega
lemma Z15 (a:R) {m l:Nat} (A:0 < l) (v:Qq R m l) (r:Fin m) (j:Fin l)
   (L:j.1=0) :
   Qj z Bc Bb a A v r j =
     Bc (Bb a (v r ⟨l-1,Nat.sub_lt A Nat.zero_lt_one⟩))
         (if r.1=0 then z
          else v ⟨r.1-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩
                 ⟨l-1,Nat.sub_lt A Nat.zero_lt_one⟩):=by
 simp only[Qj,L,if_true]
lemma Z65 (h:Qb R z o Bc Be Bb) (q Bd d Bk Bg a:R)
   {m l:Nat} (A:0 < l) (Ce:2 <= l) (M:Bb q Bd=o)
   (hd:Bb (Bc q (Be Bd)) d=o)
   (hx:Qc o Bb (Bb Bd Bd) l=o)
   (hS:Qk z o Bc Be Bb q Bd Bk Bg l=z)
   (hO:Bb Bk Bg=o) :
   Qo o Bc Be Bb q Bd
     (Qg z m l) (Qe Bc) (Qi Be) (Qd Bb)
     (Qp z o Bc Be Bb q Bd d Bk Bg (m:=m) (l:=l))
     (Qj z Bc Bb a A (m:=m))
     (Ql o Bb Bd Bk (m:=m) (l:=l))
     (Qm o Bb q Bg (m:=m) (l:=l)):=by
 have hC:∀ n,Bb (Qc o Bb (Bb Bd Bd) n) (Qc o Bb (Bb q q) n)=o:=by
  intro n; apply Z19 h; letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; simp only[D,J] at *
  grind
 have had:Qc o Bb (Bb Bd Bd) l =
     Bb (Qc o Bb (Bb Bd Bd) (l-1)) (Bb Bd Bd):=by
   obtain ⟨n,rfl⟩:∃ n,l=n+1:=⟨l-1,by omega⟩
   rfl
 have h0:Qc o Bb (Bb Bd Bd) 0=o:=rfl; have h4:Qc o Bb (Bb q q) 0=o:=rfl; letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h
 refine ⟨Z33 h m l,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
 . intro u v; funext r j
   show Qp z o Bc Be Bb q Bd d Bk Bg (Qe Bc u v) r j =
     Bc (Qp z o Bc Be Bb q Bd d Bk Bg u r j)
       (Qp z o Bc Be Bb q Bd d Bk Bg v r j)
   by_cases L:j.1+1 < l
   . rw[Z64 _ _ _ _ _ _ _ _ L,Z64 _ _ _ _ _ _ _ _ L,Z64 _ _ _ _ _ _ _ _ L]; simp only[Qe,G,D]; grind
   . rw[Z21 _ _ _ _ _ _ _ _ L,Z21 _ _ _ _ _ _ _ _ L,Z21 _ _ _ _ _ _ _ _ L]; simp only[G,I]; grind
 . intro c v; funext r j
   show Qp z o Bc Be Bb q Bd d Bk Bg (Qd Bb c v) r j =
     Bb c (Qp z o Bc Be Bb q Bd d Bk Bg v r j)
   by_cases L:j.1+1 < l
   . rw[Z64 _ _ _ _ _ _ _ _ L,Z64 _ _ _ _ _ _ _ _ L]; simp only[Qd,D]; grind
   . rw[Z21 _ _ _ _ _ _ _ _ L,Z21 _ _ _ _ _ _ _ _ L]; simp only[D,I]; grind
 . intro u v; funext r j
   show Qj z Bc Bb a A (Qe Bc u v) r j =
     Bc (Qj z Bc Bb a A u r j) (Qj z Bc Bb a A v r j)
   rcases Nat.eq_zero_or_pos j.1 with L|L
   . rw[Z15 _ _ _ _ _ L,Z15 _ _ _ _ _ L,Z15 _ _ _ _ _ L]
     split<;>simp only[Qe,G,D,I]<;>grind
   . have ⟨k,N⟩:∃ k,j.1=k+1:=⟨j.1-1,by omega⟩
     rw[Z13 _ _ _ _ _ _ N,Z13 _ _ _ _ _ _ N,Z13 _ _ _ _ _ _ N]; rfl
 . intro c v; funext r j; show Qj z Bc Bb a A (Qd Bb c v) r j=Bb c (Qj z Bc Bb a A v r j); rcases Nat.eq_zero_or_pos j.1 with L|L
   . rw[Z15 _ _ _ _ _ L,Z15 _ _ _ _ _ L]
     split<;>simp only[Qd,G,D,I]<;>grind
   . have ⟨k,N⟩:∃ k,j.1=k+1:=⟨j.1-1,by omega⟩
     rw[Z13 _ _ _ _ _ _ N,Z13 _ _ _ _ _ _ N]; rfl
 . intro u v; funext r j; simp only[Ql,Qe,G,D]; grind
 . intro c v; funext r j; simp only[Ql,Qd,D]; grind
 . intro u v; funext r j; simp only[Qm,Qe,G,D]; grind
 . intro c v; funext r j; simp only[Qm,Qd,D]; grind
 . intro v; funext r j; have k1:=hC j.1; simp only[Ql,Qm,D,J] at *; grind
 . intro v; funext r j; have k1:=hC j.1; simp only[Ql,Qm,D,J] at *; grind
 . intro v; funext r j
   show Bb (Bb Bk (Qc o Bb (Bb Bd Bd) j.1))
       (Qp z o Bc Be Bb q Bd d Bk Bg v r j) =
     Bb (Bb q q) (Qp z o Bc Be Bb q Bd d Bk Bg
       (Ql o Bb Bd Bk v) r j)
   by_cases L:j.1+1 < l
   . rw[Z64 _ _ _ _ _ _ _ _ L,Z64 _ _ _ _ _ _ _ _ L]
     have hs:Qc o Bb (Bb Bd Bd) (j.1+1) =
         Bb (Qc o Bb (Bb Bd Bd) j.1) (Bb Bd Bd):=rfl
     simp only[Ql,hs,D,J] at *; grind
   . rw[Z21 _ _ _ _ _ _ _ _ L,Z21 _ _ _ _ _ _ _ _ L]; simp only[D,I]; grind
 . intro v; funext r j
   show Bb (Bb Bk (Qc o Bb (Bb Bd Bd) j.1)) (Qj z Bc Bb a A v r j) =
     Bb (Bb Bd Bd) (Qj z Bc Bb a A (Ql o Bb Bd Bk v) r j)
   rcases Nat.eq_zero_or_pos j.1 with L|L
   . rw[Z15 _ _ _ _ _ L,Z15 _ _ _ _ _ L,L]
     split<;>simp only[Ql,G,D,I,J] at *<;>grind
   . have ⟨k,N⟩:∃ k,j.1=k+1:=⟨j.1-1,by omega⟩
     rw[Z13 _ _ _ _ _ _ N,Z13 _ _ _ _ _ _ N,N]
     have hs:Qc o Bb (Bb Bd Bd) (k+1) =
         Bb (Qc o Bb (Bb Bd Bd) k) (Bb Bd Bd):=rfl
     simp only[Ql,hs,D]; grind
 . intro v; funext r j
   show Bb (Bc q (Be Bd))
       (Bc (Qp z o Bc Be Bb q Bd d Bk Bg (Qj z Bc Bb a A v) r j)
         (Be (Qj z Bc Bb a A (Qp z o Bc Be Bb q Bd d Bk Bg v) r j))) =
     Bc (Bb (Bb Bk (Qc o Bb (Bb Bd Bd) j.1)) (v r j))
       (Be (Bb (Bb Bg (Qc o Bb (Bb q q) j.1)) (v r j)))
   have hR:∀ k,Qk z o Bc Be Bb q Bd Bk Bg (k+1) =
       Bc (Qk z o Bc Be Bb q Bd Bk Bg k)
         (Bc (Bb Bk (Qc o Bb (Bb Bd Bd) k))
           (Be (Bb Bg (Qc o Bb (Bb q q) k)))):=λ _=>rfl
   have hc:∀ k,Qs z o Bc Be Bb q Bd d Bk Bg k =
       Bb d (Qk z o Bc Be Bb q Bd Bk Bg k):=λ _=>rfl
   have h5:Qk z o Bc Be Bb q Bd Bk Bg 0=z:=rfl; rcases Nat.eq_zero_or_pos j.1 with hT|hT
   ·
     have L:j.1+1 < l:=by omega
     rw[Z64 _ _ _ _ _ _ _ _ L,Z13 _ _ _ _ _ (k:=j.1) rfl,Z15 _ _ _ _ _ hT]; have hN:¬ (l-1)+1 < l:=by omega
     rw[Z21 _ _ _ _ _ _ _ (j:=⟨l-1,Nat.sub_lt A Nat.zero_lt_one⟩) hN]; have hG:=hR 0; have e0:(⟨j.1,by omega⟩:Fin l)=j:=rfl
     rw[e0,hT]
     split
     . simp only[hc,hG,h5,h0,h4]; simp only[G,D,H,J,I] at hd ⊢; grind
     . rw[Z21 _ _ _ _ _ _ _ (j:=⟨l-1,Nat.sub_lt A Nat.zero_lt_one⟩) hN]; simp only[hc,hG,h5,h0,h4]; simp only[G,D,H,J,I] at hd ⊢; grind
   . have ⟨k,N⟩:∃ k,j.1=k+1:=⟨j.1-1,by omega⟩
     have hJ:k+1 < l:=by omega
     have hFE:Qj z Bc Bb a A (Qp z o Bc Be Bb q Bd d Bk Bg v) r j =
         Bb (Qs z o Bc Be Bb q Bd d Bk Bg j.1) (v r j):=by
       rw[Z13 _ _ _ _ _ _ N,Z64 _ _ _ _ _ _ _ (j:=⟨k,by omega⟩) hJ]
       have e1:(⟨k+1,hJ⟩:Fin l)=j:=Fin.ext N.symm; show Bb (Qs z o Bc Be Bb q Bd d Bk Bg (k+1)) (v r ⟨k+1,hJ⟩)=_; rw[e1,N]
     rw[hFE]; by_cases L:j.1+1 < l
     . rw[Z64 _ _ _ _ _ _ _ _ L,Z13 _ _ _ _ _ (k:=j.1) rfl]; have e0:(⟨j.1,by omega⟩:Fin l)=j:=rfl
       rw[e0]; have hG:=hR j.1; simp only[hc,hG]; simp only[G,D,H,J,I] at hd ⊢; grind
     . rw[Z21 _ _ _ _ _ _ _ _ L]; have hjl:j.1+1=l:=by omega
       have hG:=hR j.1; rw[hjl,hS] at hG; simp only[hc]; simp only[G,D,H,J,I] at hd hG ⊢; grind
def Bn (z:R) {m l:Nat} (k:Nat) (w:Fin m->R):Qq R m l :=
 λ r j=>if j.1=k then w r else z
def nsh (z:R) {m:Nat} (w:Fin m->R):Fin m->R :=
 λ r=>if r.1=0 then z else w ⟨r.1-1,by omega⟩
lemma Z87 (h:Qb R z o Bc Be Bb) (a:R) {m l:Nat} (A:0 < l)
   (k:Nat) (N:k+1 < l) (w:Fin m->R) :
   Qj z Bc Bb a A (Bn z k w)=Bn z (k+1) w:=by
 letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; funext r j; rcases Nat.eq_zero_or_pos j.1 with L|L
 . rw[Z15 _ _ _ _ _ L]; have e1:¬ (l-1=k):=by omega
   have e2:¬ (j.1=k+1):=by omega
   simp only[Bn,e1,e2,if_false]
   split<;>simp only[G,D,I]<;>grind
 . have ⟨k',hE⟩:∃ k',j.1=k'+1:=⟨j.1-1,by omega⟩
   rw[Z13 _ _ _ _ _ _ hE]; simp only[Bn,hE]; by_cases e:k'=k
   . simp only[e,if_true]
   . have e':¬ (k'+1=k+1):=by omega
     simp only[e,e',if_false]
lemma Z34 (h:Qb R z o Bc Be Bb) (a:R) {m l:Nat} (A:0 < l)
   (w:Fin m->R):∀ k,k < l ->
   Qa (Qj z Bc Bb a A) k (Bn z 0 w)=Bn z k w:=by
 intro k
 induction k with
 | zero=>intro _; rfl
 | succ k ih=>intro N; show Qj z Bc Bb a A (Qa (Qj z Bc Bb a A) k (Bn z 0 w))=_; rw[ih (by omega),Z87 h a A k N]
lemma Z23 (h:Qb R z o Bc Be Bb) (a:R) {m l:Nat} (A:0 < l)
   (w:Fin m->R) :
   Qa (Qj z Bc Bb a A) l (Bn z 0 w) =
     Bn z 0 (λ r=>Bc (Bb a (w r)) (nsh z w r)):=by
 have ⟨n,H⟩:∃ n,l=n+1:=⟨l-1,by omega⟩
 subst H; show Qj z Bc Bb a A (Qa (Qj z Bc Bb a A) n (Bn z 0 w))=_; rw[Z34 h a A w n (by omega)]
 funext r j; rcases Nat.eq_zero_or_pos j.1 with L|L
 . rw[Z15 _ _ _ _ _ L]; have e1:(n+1-1=n):=by omega
   simp only[Bn,L,nsh,e1,if_true]
 . have ⟨k',hE⟩:∃ k',j.1=k'+1:=⟨j.1-1,by omega⟩
   rw[Z13 _ _ _ _ _ _ hE]; have e1:¬ (k'=n):=by omega
   have e2:¬ (j.1=0):=by omega
   simp only[Bn,e1,e2,if_false]
lemma Z27 {V:Type} (P f:V->V) (hf:∀ v,P (f v)=f (P v)) :
   ∀ k v,P (Qa f k v)=Qa f k (P v):=by
 intro k
 induction k with
 | zero=>intro v; rfl
 | succ k ih=>intro v; show P (f _)=f _; rw[hf,ih]
lemma Z50 (z:R) {m:Nat} (x:Fin m->R):∀ (k:Nat) (r:Fin m),
   Qa (nsh z) k x r=if N:k <= r.1 then x ⟨r.1-k,by omega⟩ else z:=by
 intro k
 induction k with
 | zero=>intro r; show x r=_; rw[dif_pos (Nat.zero_le _)]; rfl
 | succ k ih =>
   intro r; show nsh z (Qa (nsh z) k x) r=_; simp only[nsh]; by_cases hr:r.1=0
   . have:¬ (k+1 <= r.1):=by omega
     rw[if_pos hr,dif_neg this]
   . rw[if_neg hr,ih]; by_cases N:k+1 <= r.1
     . have hE:k <= r.1-1:=by omega
       rw[dif_pos hE,dif_pos N]; congr 1; exact Fin.ext (by show r.1-1-k=r.1-(k+1); omega)
     . have hE:¬ k <= r.1-1:=by omega
       rw[dif_neg hE,dif_neg N]
lemma Z37 (z:R) {m:Nat} (k:Nat) (u:Fin m->R)
   (hu:∀ r:Fin m,r.1 < k->u r=z) :
   u=Qa (nsh z) k (λ s:Fin m=>if hs:s.1+k < m then u ⟨s.1+k,hs⟩ else z):=by
 funext r'; rw[Z50 z _ k r']; by_cases N:k <= r'.1
 . rw[dif_pos N]; have hs:r'.1-k+k < m:=by omega
   show u r'=(if hs:(r'.1-k)+k < m then u ⟨r'.1-k+k,hs⟩ else z); rw[dif_pos hs]
   have e:(⟨r'.1-k+k,hs⟩:Fin m)=r':=Fin.ext (by show r'.1-k+k=r'.1; omega)
   rw[e]
 . rw[dif_neg N]; exact hu r' (by omega)
section Nice
variable (h:Qb R z o Bc Be Bb) (Bd Bk a:R) {m l:Nat} (A:0 < l)
 (S:0 < m)
 (hμ:∀ i j:Fin l,Bb Bk (Qc o Bb (Bb Bd Bd) i.1) =
     Bb Bk (Qc o Bb (Bb Bd Bd) j.1)->i=j)
 (T:∀ x y:R,Bb x y=z->x=z ∨ y=z)
 (P:Qq R m l->Qq R m l)
 (Z:∀ u v,P (Qe Bc u v)=Qe Bc (P u) (P v))
 (O:∀ (c:R) v,P (Qd Bb c v)=Qd Bb c (P v))
 (U:∀ v,P (Ql o Bb Bd Bk v)=Ql o Bb Bd Bk (P v))
 (hF:∀ v,P (Qj z Bc Bb a A v)=Qj z Bc Bb a A (P v))
 (ht:∀ v,P (P v)=P v)
include h Z in
lemma Z79:P (Qg z m l)=Qg z m l:=by
 have e:Qe Bc (Qg z m l) (Qg z m l)=Qg z m l:=by funext r j; exact h.2.2.1 z
 have k:=Z (Qg z m l) (Qg z m l); rw[e] at k; funext r j; have kk:=congrArg (λ f=>f r j) k
 simp only[Qe] at kk; letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; simp only[Qg,G,I] at kk ⊢
 grind
include h hμ T O U in
lemma Z68 (v:Qq R m l) (j:Fin l) (hv:∀ r j',j' ≠ j->v r j'=z) :
   ∀ r j',j' ≠ j->P v r j'=z:=by
 intro r j' hL
 have hKv:Ql o Bb Bd Bk v =
     Qd Bb (Bb Bk (Qc o Bb (Bb Bd Bd) j.1)) v:=by
   funext r' j''; simp only[Ql,Qd]; by_cases e:j''=j
   . rw[e]
   . rw[hv r' j'' e,Z8 h,Z8 h]
 have k:=U v; rw[hKv,O] at k; have kk:=congrArg (λ f=>f r j') k
 simp only[Qd,Ql] at kk
 have hd0:Bb (Bc (Bb Bk (Qc o Bb (Bb Bd Bd) j.1))
     (Be (Bb Bk (Qc o Bb (Bb Bd Bd) j'.1)))) (P v r j')=z:=by
   letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; simp only[G,D,H,I] at kk ⊢
   grind
 rcases T _ _ hd0 with e|e
 . exfalso; apply hL; apply (hμ j j' _).symm; letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; simp only[G,H,I] at e
   grind
 . exact e
def P0 (z:R) (P:Qq R m l->Qq R m l) (w:Fin m->R):Fin m->R :=
 λ r=>P (Bn z 0 w) r ⟨0,A⟩
include h hμ T O U in
lemma Z61 (w:Fin m->R):P (Bn z 0 w)=Bn z 0 (P0 A z P w):=by
 funext r j; by_cases L:j.1=0
 . have e:j=⟨0,A⟩:=Fin.ext L; subst e; simp only[Bn,P0,if_true]
 . have hv:∀ r' j',j' ≠ (⟨0,A⟩:Fin l)->Bn z 0 w r' j'=z:=by
     intro r' j' hL; have:¬ j'.1=0:=λ e=>hL (Fin.ext e)
     simp only[Bn,this,if_false]
   rw[Z68 h Bd Bk hμ T P O U _ ⟨0,A⟩ hv r j (λ e=>L (by rw[e]))]
   simp only[Bn,L,if_false]
include h hμ T Z O U in
lemma Z70 (w w':Fin m->R) :
   P0 A z P (λ r=>Bc (w r) (w' r))=λ r=>Bc (P0 A z P w r) (P0 A z P w' r):=by
 have e:Bn z 0 (λ r=>Bc (w r) (w' r)) =
     Qe Bc (Bn z 0 w) (Bn z 0 w':Qq R m l):=by
   funext r j; simp only[Bn,Qe]
   split
   . rfl
   . exact (h.2.2.1 z).symm
 funext r; show P (Bn z 0 _) r ⟨0,A⟩=Bc (P (Bn z 0 w) r ⟨0,A⟩) (P (Bn z 0 w') r ⟨0,A⟩); rw[e,Z]; rfl
include h hμ T O U in
lemma Z62 (c:R) (w:Fin m->R) :
   P0 A z P (λ r=>Bb c (w r))=λ r=>Bb c (P0 A z P w r):=by
 have e:Bn z 0 (λ r=>Bb c (w r))=Qd Bb c (Bn z 0 w:Qq R m l):=by
  funext r j; simp only[Bn,Qd]
  split
  . rfl
  . exact (Z8 h c).symm
 funext r; show P (Bn z 0 _) r ⟨0,A⟩=Bb c (P (Bn z 0 w) r ⟨0,A⟩); rw[e,O]; rfl
include h hμ T Z O U hF in
lemma Z69 (w:Fin m->R):P0 A z P (nsh z w)=nsh z (P0 A z P w):=by
 have k:=Z27 P _ hF l (Bn z 0 w)
 rw[Z23 h a A,Z61 h Bd Bk A hμ T P O U,Z61 h Bd Bk A hμ T P O U,
   Z23 h a A,
   Z70 h Bd Bk A hμ T P Z O U (λ r=>Bb a (w r)) (nsh z w),
   Z62 h Bd Bk A hμ T P O U] at k
 funext r; have kk:=congrArg (λ f=>f r ⟨0,A⟩) k
 simp only[Bn,if_true] at kk; exact Z18 h kk
def Z31 (z o:R) {m:Nat}:Fin m->R:=λ r=>if r.1=0 then o else z
include h hμ T Z O U hF in
lemma Z40 (w:Fin m->R) :
   P0 A z P w ⟨0,S⟩=Bb (w ⟨0,S⟩) (P0 A z P (Z31 z o) ⟨0,S⟩):=by
 let sh:Fin m->R:=λ s=>if hs:s.1+1 < m then w ⟨s.1+1,hs⟩ else z
 have haa:w=λ r=>Bc (Bb (w ⟨0,S⟩) (Z31 z o r)) (nsh z sh r):=by
  funext r; letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; by_cases hr:r.1=0
  . have e:r=⟨0,S⟩:=Fin.ext hr; subst e; simp only[Z31,nsh,if_true,G,D,J,I]
    grind
  . have h6:r.1-1+1 < m:=by omega
    have e:(⟨r.1-1+1,h6⟩:Fin m)=r:=Fin.ext (by show r.1-1+1=r.1; omega)
    simp only[Z31,nsh,hr,if_false,sh,h6,dif_pos,e,G,D,I]
    grind
 have e1:P0 A z P w ⟨0,S⟩ =
     P0 A z P (λ r=>Bc (Bb (w ⟨0,S⟩) (Z31 z o r)) (nsh z sh r)) ⟨0,S⟩:=by
   rw[<- haa]
 rw[e1,Z70 h Bd Bk A hμ T P Z O U (λ r=>Bb (w ⟨0,S⟩) (Z31 z o r)),
   Z62 h Bd Bk A hμ T P O U,Z69 h Bd Bk a A hμ T P Z O U hF]
 show Bc _ (nsh z _ ⟨0,S⟩)=_; simp only[nsh,if_true]; exact Z9 h _
include h hμ T O U ht in
lemma Z63 (w:Fin m->R):P0 A z P (P0 A z P w)=P0 A z P w:=by
 have k:=ht (Bn z 0 w); rw[Z61 h Bd Bk A hμ T P O U,Z61 h Bd Bk A hμ T P O U] at k; funext r; have kk:=congrArg (λ f=>f r ⟨0,A⟩) k
 simp only[Bn,if_true] at kk; exact kk
include h hμ T Z O U hF ht in
lemma Z80 (hp:P0 A z P (Z31 z o) ⟨0,S⟩=z) :
    ∀ k (w:Fin m->R) (r:Fin m),r.1 < k->P0 A z P w r=z:=by
  intro k
  induction k with
  | zero=>intro _ _ hr; omega
  | succ k ih =>
    intro w r hr; have hux:=Z37 z k (P0 A z P w) (λ r' hr'=>ih w r' hr')
    have e1:P0 A z P w r=P0 A z P (P0 A z P w) r:=by rw[Z63 h Bd Bk A hμ T P O U ht]
    rw[e1,hux,Z27 (P0 A z P) (nsh (m:=m) z) (Z69 h Bd Bk a A hμ T P Z O U hF),
      Z50 z _ k r]
    by_cases N:k <= r.1
    . rw[dif_pos N]; have e2:(⟨r.1-k,by omega⟩:Fin m)=⟨0,S⟩:=Fin.ext (by show r.1-k=0; omega)
      rw[e2,Z40 h Bd Bk a A S hμ T P Z O U hF,hp,Z8 h]
    . rw[dif_neg N]
include h hμ T Z O U hF ht in
lemma Z32 (hp:P0 A z P (Z31 z o) ⟨0,S⟩=z) (v:Qq R m l) :
    P v=Qg z m l:=by
  have hP0:∀ w:Fin m->R,P0 A z P w=λ _=>z:=λ w=>funext λ r=>Z80 h Bd Bk a A S hμ T P Z O U hF ht hp m w r r.isLt
  have hab:∀ k (N:k < l) (w:Fin m->R),P (Bn z k w)=Qg z m l:=by
   intro k N w
   rw[<- Z34 h a A w k N,Z27 P _ hF,Z61 h Bd Bk A hμ T P O U,hP0,
     Z34 h a A _ k N]
   funext r j; simp only[Bn,Qg]
   split<;>rfl
  have hpk:∀ k,k <= l->P (λ r j=>if j.1 < k then v r j else z)=Qg z m l:=by
   intro k
   induction k with
   | zero =>
     intro _; have e:(λ (r:Fin m) (j:Fin l)=>if j.1 < 0 then v r j else z)=Qg z m l:=by funext r j; simp only[Nat.not_lt_zero,if_false,Qg]
     rw[e]; exact Z79 h P Z
   | succ k ih =>
     intro N
     have e:(λ (r:Fin m) (j:Fin l)=>if j.1 < k+1 then v r j else z) =
         Qe Bc (λ r j=>if j.1 < k then v r j else z)
           (Bn z k (λ r=>v r ⟨k,by omega⟩)):=by
       funext r j; simp only[Qe,Bn]; by_cases h1:j.1 < k
       . have h2:j.1 < k+1:=by omega
         have h3:¬ j.1=k:=by omega
         rw[if_pos h2,if_pos h1,if_neg h3]; exact (Z9 h _).symm
       . by_cases h3:j.1=k
         . have h2:j.1 < k+1:=by omega
           have e4:(⟨k,by omega⟩:Fin l)=j:=Fin.ext h3.symm
           rw[if_pos h2,if_neg h1,if_pos h3,e4]; exact (h.2.2.1 _).symm
         . have h2:¬ j.1 < k+1:=by omega
           rw[if_neg h2,if_neg h1,if_neg h3]; exact (h.2.2.1 _).symm
     rw[e]; refine (Z _ _).trans ?_; rw[ih (by omega),hab k (by omega)]
     funext r j; exact h.2.2.1 z
  have e:(λ (r:Fin m) (j:Fin l)=>if j.1 < l then v r j else z)=v:=by funext r j; simp only[j.isLt,if_true]
  rw[<- e]; exact hpk l (Nat.le_refl l)
end Nice
lemma Z35 (h:Qb R z o Bc Be Bb) {m l:Nat} (x:Qq R m l) :
   Qi Be x=Qd Bb (Be o) x:=by
 funext r j; simp only[Qi,Qd]; rw[Z24 h,h.2.2.2.2.2.2.1]
lemma Z55 (h:Qb R z o Bc Be Bb) (q Bd d Bk Bg a:R)
   {m l:Nat} (A:0 < l) (S:0 < m)
   (hμ:∀ i j:Fin l,Bb Bk (Qc o Bb (Bb Bd Bd) i.1) =
     Bb Bk (Qc o Bb (Bb Bd Bd) j.1)->i=j)
   (T:∀ x y:R,Bb x y=z->x=z ∨ y=z)
   (P:Qq R m l->Qq R m l)
   (hP:Qt (Qe Bc) (Qd Bb)
     (Qp z o Bc Be Bb q Bd d Bk Bg (m:=m) (l:=l))
     (Qj z Bc Bb a A (m:=m)) (Ql o Bb Bd Bk (m:=m) (l:=l))
     (Qm o Bb q Bg (m:=m) (l:=l))
     (Qe Bc) (Qd Bb)
     (Qp z o Bc Be Bb q Bd d Bk Bg (m:=m) (l:=l))
     (Qj z Bc Bb a A (m:=m)) (Ql o Bb Bd Bk (m:=m) (l:=l))
     (Qm o Bb q Bg (m:=m) (l:=l)) P)
   (ht:∀ v,P (P v)=P v) :
   (∀ v,P v=Qg z m l) ∨ (∀ v,P v=v):=by
 have Z:=hP.1.1; have O:=hP.1.2; have hF:=hP.2.2.1; have U:=hP.2.2.2.1
 have h7:=Z40 h Bd Bk a A S hμ T P Z O U hF
   (P0 A z P (Z31 z o))
 rw[Z63 h Bd Bk A hμ T P O U ht] at h7
 have hsq:Bb (P0 A z P (Z31 z o) ⟨0,S⟩)
     (Bc (P0 A z P (Z31 z o) ⟨0,S⟩) (Be o))=z:=by
   letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; simp only[G,D,H,J,I] at h7 ⊢
   grind
 rcases T _ _ hsq with hp|hp
 . exact Or.inl (Z32 h Bd Bk a A S hμ T P Z O U hF ht hp)
 . right
   have hp1:P0 A z P (Z31 z o) ⟨0,S⟩=o:=by
    letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; simp only[G,H,J,I] at hp ⊢
    grind
   let Q:Qq R m l->Qq R m l:=λ v=>Qe Bc v (Qi Be (P v))
   letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h
   have qadd:∀ u v,Q (Qe Bc u v)=Qe Bc (Q u) (Q v):=by
    intro u v; show Qe Bc (Qe Bc u v) (Qi Be (P (Qe Bc u v)))=_; rw[Z]; funext r j; simp only[Q,Qe,Qi,G,H]
    grind
   have qsm:∀ (c:R) v,Q (Qd Bb c v)=Qd Bb c (Q v):=by
    intro c v; show Qe Bc (Qd Bb c v) (Qi Be (P (Qd Bb c v)))=_; rw[O]; funext r j; simp only[Q,Qe,Qi,Qd,G,H,D]
    grind
   have qK:∀ v,Q (Ql o Bb Bd Bk v)=Ql o Bb Bd Bk (Q v):=by
    intro v; show Qe Bc (Ql o Bb Bd Bk v) (Qi Be (P (Ql o Bb Bd Bk v)))=_; rw[U]; funext r j; simp only[Q,Qe,Qi,Ql,G,H,D]
    grind
   have qF:∀ v,Q (Qj z Bc Bb a A v)=Qj z Bc Bb a A (Q v):=by
    intro v; show Qe Bc (Qj z Bc Bb a A v) (Qi Be (P (Qj z Bc Bb a A v)))=_; rw[hF]; funext r j
    show Bc (Qj z Bc Bb a A v r j) (Be (Qj z Bc Bb a A (P v) r j)) =
      Qj z Bc Bb a A (Q v) r j
    rcases Nat.eq_zero_or_pos j.1 with L|L
    . rw[Z15 _ _ _ _ _ L,Z15 _ _ _ _ _ L,Z15 _ _ _ _ _ L]
      split<;>simp only[Q,Qe,Qi,G,H,D,I]<;>grind
    . have ⟨k,N⟩:∃ k,j.1=k+1:=⟨j.1-1,by omega⟩
      rw[Z13 _ _ _ _ _ _ N,Z13 _ _ _ _ _ _ N,Z13 _ _ _ _ _ _ N]; rfl
   have hac:∀ x,P (Qi Be x)=Qi Be (P x):=by intro x; rw[Z35 h,O,Z35 h]
   have qid:∀ v,Q (Q v)=Q v:=by
    intro v; show Qe Bc (Q v) (Qi Be (P (Qe Bc v (Qi Be (P v)))))=Q v; rw[Z,hac,ht]; funext r j; simp only[Q,Qe,Qi,G,H]
    grind
   have hq0:P0 A z Q (Z31 z o) ⟨0,S⟩=z:=by
    show Bc (Bn z 0 (Z31 z o) ⟨0,S⟩ ⟨0,A⟩)
      (Be (P (Bn z 0 (Z31 z o)) ⟨0,S⟩ ⟨0,A⟩))=z
    have e:P (Bn z 0 (Z31 z o)) ⟨0,S⟩ ⟨0,A⟩=o:=hp1; rw[e]; simp only[Bn,Z31,if_true,G,H,J,I]
    grind
   have hQ:=Z32 h Bd Bk a A S hμ T Q qadd qsm qK qF qid hq0; intro v; funext r j; have k:=congrArg (λ f=>f r j) (hQ v)
   simp only[Q,Qe,Qi,Qg,G,H,I] at k
   grind
lemma Z56 (h:Qb R z o Bc Be Bb) (Cj:o ≠ z) (a:R) {m l:Nat}
   (A:0 < l) (S:0 < m) (hH:a ≠ z ∨ 2 <= m) :
   ∃ v:Qq R m l,Qa (Qj z Bc Bb a A) l v ≠ Qg z m l:=by
 refine ⟨Bn z 0 (Z31 z o),λ hv => ?_⟩
 rw[Z23 h a A] at hv; letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; rcases hH with hH|hH
 . have k:=congrArg (λ f=>f ⟨0,S⟩ ⟨0,A⟩) hv
   simp only[Bn,Z31,nsh,Qg,if_true] at k; apply hH; simp only[G,D,J,I] at k ⊢
   grind
 . have k:=congrArg (λ f=>f ⟨1,by omega⟩ ⟨0,A⟩) hv
   simp only[Bn,Z31,nsh,Qg,if_true] at k; have e1:¬ ((1:Nat)=0):=by decide
   simp only[e1,if_false] at k; apply Cj; have e2:((⟨1-1,by omega⟩:Fin m).1=0):=rfl
   simp only[e2,if_true,G,D,J,I] at k ⊢
   grind
lemma Z29 {V W:Type} (P:V->W) (f:V->V) (g:W->W)
   (hf:∀ v,P (f v)=g (P v)):∀ k v,P (Qa f k v)=Qa g k (P v):=by
 intro k
 induction k with
 | zero=>intro v; rfl
 | succ k ih=>intro v; show P (f _)=g _; rw[hf,ih]
lemma Z47 (h:Qb R z o Bc Be Bb) (x:R) (a b:Nat) :
   Qc o Bb (Qc o Bb x a) b=Qc o Bb x (a*b):=by
 induction b with
 | zero=>rfl
 | succ b ih=>show Bb (Qc o Bb (Qc o Bb x a) b) (Qc o Bb x a)=_; rw[ih,Nat.mul_succ,Z66 h]
lemma Z83 (h:Qb R z o Bc Be Bb) (Bd Bk:R) {m l:Nat}
   (v:Qq R m l) (r:Fin m) (j:Fin l):∀ k,
   Qa (Ql o Bb Bd Bk) k v r j =
     Bb (Qc o Bb (Bb Bk (Qc o Bb (Bb Bd Bd) j.1)) k) (v r j):=by
 intro k
 induction k with
 | zero=>exact (h.2.2.2.2.2.2.1 _).symm
 | succ k ih =>
   show Bb (Bb Bk (Qc o Bb (Bb Bd Bd) j.1))
     (Qa (Ql o Bb Bd Bk) k v r j)=_
   rw[ih]
   show _=Bb (Bb (Qc o Bb (Bb Bk (Qc o Bb (Bb Bd Bd) j.1)) k)
     (Bb Bk (Qc o Bb (Bb Bd Bd) j.1))) (v r j)
   letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; simp only[D]
   grind
lemma Z60 (h:Qb R z o Bc Be Bb) (Bd Bk:R) {m l:Nat}
   (hx:Qc o Bb (Bb Bd Bd) l=o) (v:Qq R m l) :
   Qa (Ql o Bb Bd Bk) l v=Qd Bb (Qc o Bb Bk l) v:=by
 funext r j; rw[Z83 h]; simp only[Qd]; rw[<- Z49 h,Z47 h,Nat.mul_comm,<- Z47 h,hx,Z48 h,Z6 h]
lemma Z77 (h:Qb R z o Bc Be Bb) (a:R) {l:Nat} (A:0 < l)
   (v:Qq R 1 l) (r:Fin 1):∀ k (hJ:k <= l) (j:Fin l),
   Qa (Qj z Bc Bb a A) k v r j =
     if N:k <= j.1 then v r ⟨j.1-k,by omega⟩
     else Bb a (v r ⟨j.1+l-k,by omega⟩):=by
 intro k
 induction k with
 | zero=>intro _ j; rw[dif_pos (Nat.zero_le _)]; rfl
 | succ k ih =>
   intro hJ j; show Qj z Bc Bb a A (Qa (Qj z Bc Bb a A) k v) r j=_; have hr:r.1=0:=by omega
   rcases Nat.eq_zero_or_pos j.1 with L|L
   . rw[Z15 _ _ _ _ _ L,if_pos hr,ih (by omega),Z9 h]
     have h1:k <= (⟨l-1,Nat.sub_lt A Nat.zero_lt_one⟩:Fin l).1:=by show k <= l-1; omega
     have h2:¬ (k+1 <= j.1):=by omega
     rw[dif_pos h1,dif_neg h2]
     have e:(⟨(⟨l-1,Nat.sub_lt A Nat.zero_lt_one⟩:Fin l).1-k,by omega⟩:Fin l) =
         ⟨j.1+l-(k+1),by omega⟩:=Fin.ext (by show l-1-k=j.1+l-(k+1); omega)
     rw[e]
   . have ⟨j',hL⟩:∃ j',j.1=j'+1:=⟨j.1-1,by omega⟩
     rw[Z13 _ _ _ _ _ _ hL,ih (by omega)]
     by_cases N:k <= j'
     . have hW:k+1 <= j.1:=by omega
       rw[dif_pos N,dif_pos hW]
       have e:(⟨(⟨j',by omega⟩:Fin l).1-k,by omega⟩:Fin l) =
           ⟨j.1-(k+1),by omega⟩:=Fin.ext (by show j'-k=j.1-(k+1); omega)
       rw[e]
     . have hW:¬ (k+1 <= j.1):=by omega
       rw[dif_neg N,dif_neg hW]; exact congrArg (λ t=>Bb a (v r t)) (Fin.ext (by show j'+l-k=j.1+l-(k+1); omega))
lemma Z51 (h:Qb R z o Bc Be Bb) (a:R) {l:Nat} (A:0 < l)
   (v:Qq R 1 l):Qa (Qj z Bc Bb a A) l v=Qd Bb a v:=by
 funext r j; rw[Z77 h a A v r l (Nat.le_refl l) j,dif_neg (by omega)]
 have e:(⟨j.1+l-l,by omega⟩:Fin l)=j:=Fin.ext (by show j.1+l-l=j.1; omega)
 rw[e]; rfl
end Scal
lemma part3 :
   (∀ (R:Type) (z o:R) (Bc:R->R->R) (Be:R->R) (Bb:R->R->R)
      (q Bd d:R) (l:Nat),
      Qr R z o Bc Be Bb ->
      Bb q Bd=o ->
      Bb (Bc q (Be Bd)) d=o ->
      (Ce:2 <= l) ->
      Qc o Bb (Bb q q) l=o ->
      Qh z o Bc Bb (Bb q q) l=z ->
      (∀ (i j:Fin l),i ≠ j ->
        Qc o Bb (Bb q q) i.1 ≠ Qc o Bb (Bb q q) j.1) ->
      (∀ (m:Nat),0 < m->∀ (Bk Bg a:R),
        Bb Bk Bg=o ->
        let A:0 < l:=Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) Ce; let E:=Qp z o Bc Be Bb q Bd d Bk Bg (m:=m) (l:=l)
        let F:=Qj z Bc Bb a A (m:=m); let K:=Ql o Bb Bd Bk (m:=m) (l:=l); let Bj:=Qm o Bb q Bg (m:=m) (l:=l)
        Qo o Bc Be Bb q Bd
          (Qg z m l) (Qe Bc) (Qi Be) (Qd Bb) E F K Bj ∧
        (∀ (P:Qq R m l->Qq R m l),
          Qt (Qe Bc) (Qd Bb) E F K Bj
                     (Qe Bc) (Qd Bb) E F K Bj P ->
          (∀ v,P (P v)=P v) ->
          (∀ v,P v=Qg z m l) ∨ (∀ v,P v=v)) ∧
        ((a ≠ z ∨ 2 <= m)->∃ v:Qq R m l,Qa F l v ≠ Qg z m l)) ∧
      (∀ (By Bt a1 Bx Bs a2:R),
        Bb By Bt=o ->
        Bb Bx Bs=o ->
        (a1 ≠ a2 ∨ Qc o Bb By l ≠ Qc o Bb Bx l) ->
        let A:0 < l:=Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) Ce
        ∀ (Bv:Qq R 1 l->Qq R 1 l),
          Qt (Qe Bc) (Qd Bb)
            (Qp z o Bc Be Bb q Bd d By Bt)
            (Qj z Bc Bb a1 A)
            (Ql o Bb Bd By)
            (Qm o Bb q Bt)
            (Qe Bc) (Qd Bb)
            (Qp z o Bc Be Bb q Bd d Bx Bs)
            (Qj z Bc Bb a2 A)
            (Ql o Bb Bd Bx)
            (Qm o Bb q Bs)
            Bv ->
          ∀ v,Bv v=Qg z 1 l)):=by
 intro R z o Bc Be Bb q Bd d l hD M hd Ce hM hB hX; have h:=hD.1; have A:0 < l:=by omega
 have hC:∀ n,Bb (Qc o Bb (Bb Bd Bd) n) (Qc o Bb (Bb q q) n)=o:=by
  intro n; apply Z19 h; letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; simp only[D,J] at *
  grind
 have hx:Qc o Bb (Bb Bd Bd) l=o:=by have k:=hC l; rw[hM,Z6 h] at k; exact k
 refine ⟨λ m S Bk Bg a hO => ?_,λ By Bt a1 Bx Bs a2 h1 h2 hw => ?_⟩
 . intro hI E F K Bj
   have hμ:∀ i j:Fin l,Bb Bk (Qc o Bb (Bb Bd Bd) i.1) =
       Bb Bk (Qc o Bb (Bb Bd Bd) j.1)->i=j:=by
     intro i j e; refine Classical.byContradiction λ hw=>hX i j hw ?_
     have k1:=hC i.1; have k2:=hC j.1; letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; simp only[D,J] at *
     grind
   refine ⟨Z65 h q Bd d Bk Bg a hI Ce M hd hx (Z71 h M A hB) hO,
     λ P hP ht=>Z55 h q Bd d Bk Bg a hI S hμ hD.2.2 P hP ht,
     λ hH=>Z56 h hD.2.1 a hI S hH⟩
 . intro hI Bv hy v; have kF:=Z29 Bv _ _ hy.2.2.1 l v; rw[Z51 h a1 hI,Z51 h a2 hI,hy.1.2] at kF; have kK:=Z29 Bv _ _ hy.2.2.2.1 l v
   rw[Z60 h Bd By hx,Z60 h Bd Bx hx,hy.1.2] at kK; funext r j; have eF:=congrArg (λ f=>f r j) kF
   have eK:=congrArg (λ f=>f r j) kK
   simp only[Qd] at eF eK
   have key:∀ c1 c2:R,c1 ≠ c2->Bb c1 (Bv v r j)=Bb c2 (Bv v r j) ->
       Bv v r j=z:=by
     intro c1 c2 hc e
     have e2:Bb (Bc c1 (Be c2)) (Bv v r j)=z:=by
      letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; simp only[G,D,H,I] at e ⊢
      grind
     rcases hD.2.2 _ _ e2 with e3|e3
     . exfalso; apply hc; letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; simp only[G,H,I] at e3
       grind
     . exact e3
   rcases hw with hw|hw
   . exact key _ _ hw eF
   . exact key _ _ hw eK
section P1
variable {R:Type} {z o:R} {Bc:R->R->R} {Be:R->R} {Bb:R->R->R}
variable {V:Type} {zV:V} {Bh:V->V->V} {Bm:V->V} {Bf:R->V->V}
variable (h:Qb R z o Bc Be Bb) (B:Qn R o Bc Bb V zV Bh Bm Bf)
include B in
lemma Z4 (a b:R) (u:V):Bf a (Bf b u)=Bf (Bb a b) u :=
 (B.2.2.2.2.2.2.1 a b u).symm
include h B in
lemma Z58 (u:V):Bm u=Bf (Be o) u:=by
 apply Z26 B (a:=u); have e1:Bh u (Bm u)=zV:=by rw[B.2.1]; exact B.2.2.2.1 u
 rw[e1]; have e2:Bh u (Bf (Be o) u)=Bf (Bc o (Be o)) u:=by rw[B.2.2.2.2.2.1,B.2.2.2.2.2.2.2]
 rw[e2]; have e3:Bc o (Be o)=z:=by rw[h.2.1]; exact h.2.2.2.1 o
 rw[e3,Z10 h B]
include B in
lemma Z12 (a:R) (u v:V):Bf a (Bh u v)=Bh (Bf a u) (Bf a v) :=
 B.2.2.2.2.1 a u v
include B in
lemma Z20 (a b:R) (u:V):Bf (Bc a b) u=Bh (Bf a u) (Bf b u) :=
 B.2.2.2.2.2.1 a b u
include B in
lemma Z5 (u:V):Bf o u=u:=B.2.2.2.2.2.2.2 u
include B in
lemma Z59 (X Y W:V) {a1 a2 a3 b1 b2 b3:R} (e1:a1=b1) (e2:a2=b2) (e3:a3=b3) :
   Bh (Bf a1 X) (Bh (Bf a2 Y) (Bf a3 W)) =
     Bh (Bf b1 X) (Bh (Bf b2 Y) (Bf b3 W)):=by
 rw[e1,e2,e3]
include B in
lemma Z43 (X Y W:V) (a1 a2 a3 b2 b3:R) :
   Bh (Bh (Bf a1 X) (Bh (Bf a2 Y) (Bf a3 W))) (Bh (Bf b2 Y) (Bf b3 W)) =
     Bh (Bf a1 X) (Bh (Bf (Bc a2 b2) Y) (Bf (Bc a3 b3) W)):=by
 rw[Z20 B,Z20 B,B.1]; congr 1; rw[B.1,B.1,<- B.1 (Bf a3 W),B.2.1 (Bf a3 W) (Bf b2 Y),B.1]
variable {q Bd:R} {E F K Bj:V->V}
variable (h:Qb R z o Bc Be Bb) (M:Bb q Bd=o)
variable (p:Qo o Bc Be Bb q Bd zV Bh Bm Bf E F K Bj)
include h M in
lemma Z38:Bb (Bb Bd Bd) (Bb q q)=o:=by
 letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; simp only[D,J] at *
 grind
include h M in
lemma Z42:Bb (Bb q q) (Bb Bd Bd)=o:=by rw[h.2.2.2.2.2.1]; exact Z38 h M
include h M p in
lemma Z73 (v:V):Bj (E v)=Bf (Bb Bd Bd) (E (Bj v)):=by
 have k:=p.2.2.2.2.2.2.2.1 (Bj v); rw[p.2.2.2.2.2.1] at k; have k2:=congrArg Bj k; rw[p.2.2.2.2.2.2.1,p.2.2.2.2.1.2] at k2
 rw[k2,Z4 p.1,Z38 h M,Z5 p.1]
include h M p in
lemma Z72 (v:V):Bj (F v)=Bf (Bb q q) (F (Bj v)):=by
 have k:=p.2.2.2.2.2.2.2.2.1 (Bj v); rw[p.2.2.2.2.2.1] at k; have k2:=congrArg Bj k; rw[p.2.2.2.2.2.2.1,p.2.2.2.2.1.2] at k2
 rw[k2,Z4 p.1,Z42 h M,Z5 p.1]
include p in
lemma Z41 (a:R):Bf a zV=zV:=by have B:=p.1; apply Z26 B (a:=Bf a zV); rw[<- Z12 B,Z11 B,Z11 B]
include h p in
lemma Z82 (v:V):Bf (Bc q (Be Bd)) (E (F v)) =
   Bh (Bf (Bc q (Be Bd)) (F (E v))) (Bh (K v) (Bm (Bj v))):=by
 have B:=p.1; have k:=p.2.2.2.2.2.2.2.2.2 v; rw[Z12 B] at k; rw[<- k]
 have e:Bh (Bf (Bc q (Be Bd)) (Bm (F (E v))))
     (Bf (Bc q (Be Bd)) (F (E v)))=zV:=by
   rw[<- Z12 B,B.2.2.2.1,Z41 p]
 rw[B.2.1 (Bf _ (F (E v))),B.1,e,Z11 B]
include h p in
lemma Z74 (v:V) :
   Bf (Bb (Bc q (Be Bd)) (Bc q (Be Bd))) (E (F v)) =
     Bh (Bf (Bb (Bc q (Be Bd)) (Bc q (Be Bd))) (F (E v)))
       (Bh (Bf (Bc q (Be Bd)) (K v))
         (Bf (Be (Bc q (Be Bd))) (Bj v))):=by
 have B:=p.1
 rw[<- Z4 B,Z82 h p,Z12 B,Z12 B,Z4 B,
   Z58 h B (Bj v),Z4 B]
 have e:Bb (Bc q (Be Bd)) (Be o)=Be (Bc q (Be Bd)):=by
  letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; simp only[G,D,H,J]
  grind
 rw[e]
lemma Z22 (v:V):Qf Bc Be Bb q Bd Bh Bf E F K Bj v =
   Bh (Bf (Bb (Bc q (Be Bd)) (Bc q (Be Bd))) (F (E v)))
     (Bh (Bf q (K v)) (Bf Bd (Bj v))):=rfl
include h M p in
lemma Z75 (v:V):Qf Bc Be Bb q Bd Bh Bf E F K Bj v =
   casimirOpAlt Bc Be Bb q Bd Bh Bf E F K Bj v:=by
 have B:=p.1
 show _=Bh (Bf (Bb (Bc q (Be Bd)) (Bc q (Be Bd))) (E (F v)))
     (Bh (Bf Bd (K v)) (Bf q (Bj v)))
 rw[Z74 h p,Z43 B,Z22]; letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; apply Z59 B _ _ _ rfl
 . simp only[G,H]; grind
 . simp only[G,H]; grind
include h M p in
lemma Z84 (v:V):Qf Bc Be Bb q Bd Bh Bf E F K Bj (K v) =
   K (Qf Bc Be Bb q Bd Bh Bf E F K Bj v):=by
 have B:=p.1
 rw[Z22,Z22,p.2.2.2.1.1,p.2.2.2.1.1,p.2.2.2.1.2,p.2.2.2.1.2,p.2.2.2.1.2,
   p.2.2.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2.1,p.2.2.1.2,Z4 B,Z4 B,
   h.2.2.2.2.1,Z38 h M,Z6 h,p.2.2.2.2.2.1,p.2.2.2.2.2.2.1]
include h M p in
lemma Z78 (v:V):Qf Bc Be Bb q Bd Bh Bf E F K Bj (Bj v) =
   Bj (Qf Bc Be Bb q Bd Bh Bf E F K Bj v):=by
 have B:=p.1
 rw[Z22,Z22,p.2.2.2.2.1.1,p.2.2.2.2.1.1,p.2.2.2.2.1.2,p.2.2.2.2.1.2,
   p.2.2.2.2.1.2,Z72 h M p,Z73 h M p,p.2.2.1.2,Z4 B,Z4 B,
   h.2.2.2.2.1,Z42 h M,Z6 h,p.2.2.2.2.2.1,p.2.2.2.2.2.2.1]
include h M p in
lemma Z86 (v:V):Qf Bc Be Bb q Bd Bh Bf E F K Bj (E v) =
   E (Qf Bc Be Bb q Bd Bh Bf E F K Bj v):=by
 have B:=p.1
 rw[Z22,Z22,p.2.1.1,p.2.1.1,p.2.1.2,p.2.1.2,p.2.1.2,Z74 h p (E v),
   p.2.2.2.2.2.2.2.1,Z73 h M p]
 simp only[Z4 B]; rw[Z43 B]; letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; apply Z59 B _ _ _ rfl
 . simp only[G,D,H,J] at *; grind
 . simp only[G,D,H,J] at *; grind
include h M p in
lemma Z85 (v:V):Qf Bc Be Bb q Bd Bh Bf E F K Bj (F v) =
   F (Qf Bc Be Bb q Bd Bh Bf E F K Bj v):=by
 have B:=p.1
 rw[Z22,Z22,<- p.2.2.1.2 _ (E (F v)),Z74 h p v,p.2.2.1.1,p.2.2.1.1,
   p.2.2.1.1,p.2.2.1.1,p.2.2.1.2,p.2.2.1.2,p.2.2.1.2,p.2.2.1.2,p.2.2.1.2,
   p.2.2.2.2.2.2.2.2.1,Z72 h M p]
 simp only[Z4 B]; rw[Z43 B]; letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; apply Z59 B _ _ _ rfl
 . simp only[G,D,H,J] at *; grind
 . simp only[G,D,H,J] at *; grind
include h p in
lemma Z28 (c:R) (w:V):Bm (Bf c w)=Bf (Be c) w:=by have B:=p.1; rw[Z58 h B,Z4 B,Z24 h,h.2.2.2.2.2.2.1]
include h p in
lemma Z36 (f:V->V) (hf:∀ (c:R) u,f (Bf c u)=Bf c (f u)) (u:V) :
   f (Bm u)=Bm (f u):=by
 have B:=p.1; rw[Z58 h B,hf,<- Z58 h B]
include p in
lemma Z44 (X Y:V) (a b c d:R) :
   Bh (Bh (Bf a X) (Bf b Y)) (Bh (Bf c X) (Bf d Y)) =
     Bh (Bf (Bc a c) X) (Bf (Bc b d) Y):=by
 have B:=p.1
 rw[Z20 B,Z20 B,B.1,B.1,<- B.1 (Bf b Y),B.2.1 (Bf b Y),
   B.1,<- B.1 (Bf c X)]
lemma Z52 {W:Type} (f:W->W):∀ n v,Qa f n (f v)=f (Qa f n v):=by
 intro n
 induction n with
 | zero=>intro v; rfl
 | succ n ih=>intro v; show f (Qa f n (f v))=f (f (Qa f n v)); rw[ih]
include p in
lemma KnE (v:V):∀ n,Qa K n (E v)=Bf (Qc o Bb (Bb q q) n) (E (Qa K n v)):=by
 have B:=p.1; intro n
 induction n with
 | zero=>exact (Z5 B _).symm
 | succ n ih =>
   show K (Qa K n (E v))=Bf (Bb (Qc o Bb (Bb q q) n) (Bb q q)) (E (K (Qa K n v))); rw[ih,p.2.2.2.1.2,p.2.2.2.2.2.2.2.1,Z4 B]
include p in
lemma KnF (v:V):∀ n,Qa K n (F v) =
   Bf (Qc o Bb (Bb Bd Bd) n) (F (Qa K n v)):=by
 have B:=p.1; intro n
 induction n with
 | zero=>exact (Z5 B _).symm
 | succ n ih =>
   show K (Qa K n (F v)) =
     Bf (Bb (Qc o Bb (Bb Bd Bd) n) (Bb Bd Bd)) (F (K (Qa K n v)))
   rw[ih,p.2.2.2.1.2,p.2.2.2.2.2.2.2.2.1,Z4 B]
include p in
lemma Z90 (v:V):∀ n,Qa K n (Bj v)=Bj (Qa K n v):=by
 intro n
 induction n with
 | zero=>rfl
 | succ n ih=>show K (Qa K n (Bj v))=Bj (K (Qa K n v)); rw[ih,p.2.2.2.2.2.1,p.2.2.2.2.2.2.1]
lemma Z25 {W:Type} (f g:W->W) (c:R) (sm:R->W->W)
   (mul:R->R->R) (Ck:∀ u,f (g u)=sm c (g (f u)))
   (hg:∀ (a:R) u,g (sm a u)=sm a (g u))
   (Ch:∀ a b u,sm a (sm b u)=sm (mul a b) u) (Cf:R) (h1:∀ u,sm Cf u=u)
   (hY:∀ a b,mul a b=mul b a) :
   ∀ n u,f (Qa g n u)=sm (Qc Cf mul c n) (Qa g n (f u)):=by
 intro n
 induction n with
 | zero=>intro u; exact (h1 _).symm
 | succ n ih=>intro u; show f (g (Qa g n u))=sm (mul (Qc Cf mul c n) c) (g (Qa g n (f u))); rw[Ck,ih,hg,Ch,hY]
include p in
lemma Z45 (a b c:V):Bh (Bh a (Bm b)) (Bh b c)=Bh a c:=by have B:=p.1; rw[B.1,<- B.1 (Bm b),B.2.2.2.1,B.2.2.1]
include h M p in
lemma KEn:∀ n u,K (Qa E n u)=Bf (Qc o Bb (Bb q q) n) (Qa E n (K u)) :=
 Z25 K E (Bb q q) Bf Bb p.2.2.2.2.2.2.2.1 p.2.1.2 (Z4 p.1) o
   (Z5 p.1) h.2.2.2.2.2.1
include h M p in
lemma Z92:∀ n u,Bj (Qa E n u) =
   Bf (Qc o Bb (Bb Bd Bd) n) (Qa E n (Bj u)) :=
 Z25 Bj E (Bb Bd Bd) Bf Bb (Z73 h M p) p.2.1.2 (Z4 p.1) o
   (Z5 p.1) h.2.2.2.2.2.1
include h M p in
lemma KFn:∀ n u,K (Qa F n u) =
   Bf (Qc o Bb (Bb Bd Bd) n) (Qa F n (K u)) :=
 Z25 K F (Bb Bd Bd) Bf Bb p.2.2.2.2.2.2.2.2.1 p.2.2.1.2 (Z4 p.1) o
   (Z5 p.1) h.2.2.2.2.2.1
include h M p in
lemma Z91:∀ n u,Bj (Qa F n u) =
   Bf (Qc o Bb (Bb q q) n) (Qa F n (Bj u)) :=
 Z25 Bj F (Bb q q) Bf Bb (Z72 h M p) p.2.2.1.2 (Z4 p.1) o
   (Z5 p.1) h.2.2.2.2.2.1
include h p in
lemma Z46 (v:V) :
   Bf (Bc q (Be Bd)) (Bh (E (F v)) (Bm (F (E v)))) =
     Bh (Bf (Bc z o) (K v)) (Bf (Be (Bc z o)) (Bj v)):=by
 have B:=p.1; rw[p.2.2.2.2.2.2.2.2.2,h.2.2.1,Z5 B,Z58 h B]
include h M p in
lemma Z89 (v:V):∀ n,
   Bf (Bc q (Be Bd)) (Bh (Qa E (n+1) (F v)) (Bm (F (Qa E (n+1) v)))) =
     Bh (Bf (Qh z o Bc Bb (Bb q q) (n+1)) (Qa E n (K v)))
       (Bf (Be (Qh z o Bc Bb (Bb Bd Bd) (n+1))) (Qa E n (Bj v))):=by
 have B:=p.1; intro n
 induction n with
 | zero=>exact Z46 h p v
 | succ n ih =>
   show Bf (Bc q (Be Bd)) (Bh (E (Qa E (n+1) (F v)))
     (Bm (F (E (Qa E (n+1) v)))))=_
   have key:Bh (E (Qa E (n+1) (F v))) (Bm (F (E (Qa E (n+1) v)))) =
       Bh (E (Bh (Qa E (n+1) (F v)) (Bm (F (Qa E (n+1) v)))))
         (Bh (E (F (Qa E (n+1) v))) (Bm (F (E (Qa E (n+1) v))))):=by
     rw[p.2.1.1,Z36 h p E p.2.1.2,Z45 p]
   rw[key,Z12 B,<- p.2.1.2,ih,p.2.2.2.2.2.2.2.2.2,p.2.1.1,p.2.1.2,p.2.1.2,
     KEn h M p,Z92 h M p,Z28 h p]
   refine (Z44 p (Qa E (n+1) (K v)) (Qa E (n+1) (Bj v)) _ _ _ _).trans ?_
   show _=Bh (Bf (Bc (Qh z o Bc Bb (Bb q q) (n+1))
       (Qc o Bb (Bb q q) (n+1))) _)
     (Bf (Be (Bc (Qh z o Bc Bb (Bb Bd Bd) (n+1))
       (Qc o Bb (Bb Bd Bd) (n+1)))) _)
   letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; congr 2; simp only[G,H]
   grind
include h M p in
lemma Z88 (v:V):∀ n,
   Bf (Bc q (Be Bd)) (Bh (E (Qa F (n+1) v)) (Bm (Qa F (n+1) (E v)))) =
     Bh (Bf (Qh z o Bc Bb (Bb Bd Bd) (n+1)) (Qa F n (K v)))
       (Bf (Be (Qh z o Bc Bb (Bb q q) (n+1))) (Qa F n (Bj v))):=by
 have B:=p.1; intro n
 induction n with
 | zero=>exact Z46 h p v
 | succ n ih =>
   show Bf (Bc q (Be Bd)) (Bh (E (F (Qa F (n+1) v)))
     (Bm (F (Qa F (n+1) (E v)))))=_
   have key:Bh (E (F (Qa F (n+1) v))) (Bm (F (Qa F (n+1) (E v)))) =
       Bh (Bh (E (F (Qa F (n+1) v))) (Bm (F (E (Qa F (n+1) v)))))
         (F (Bh (E (Qa F (n+1) v)) (Bm (Qa F (n+1) (E v))))):=by
     rw[p.2.2.1.1,Z36 h p F p.2.2.1.2,Z45 p]
   rw[key,Z12 B,<- p.2.2.1.2,ih,p.2.2.2.2.2.2.2.2.2,p.2.2.1.1,p.2.2.1.2,
     p.2.2.1.2,KFn h M p,Z91 h M p,Z28 h p]
   refine (Z44 p (Qa F (n+1) (K v)) (Qa F (n+1) (Bj v)) _ _ _ _).trans ?_
   show _=Bh (Bf (Bc (Qh z o Bc Bb (Bb Bd Bd) (n+1))
       (Qc o Bb (Bb Bd Bd) (n+1))) _)
     (Bf (Be (Bc (Qh z o Bc Bb (Bb q q) (n+1))
       (Qc o Bb (Bb q q) (n+1)))) _)
   letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; congr 2
   . simp only[G]; grind
   . simp only[G,H]; grind
end P1
lemma part1 :
   (∀ (R V:Type) (z o:R) (Bc:R->R->R) (Be:R->R) (Bb:R->R->R)
      (q Bd:R) (zV:V) (Bh:V->V->V) (Bm:V->V) (Bf:R->V->V)
      (E F K Bj:V->V),
      Qb R z o Bc Be Bb ->
      Bb q Bd=o ->
      Qo o Bc Be Bb q Bd zV Bh Bm Bf E F K Bj ->
      (∀ v,Qf Bc Be Bb q Bd Bh Bf E F K Bj v =
            casimirOpAlt Bc Be Bb q Bd Bh Bf E F K Bj v) ∧
      (∀ v,Qf Bc Be Bb q Bd Bh Bf E F K Bj (E v) =
            E (Qf Bc Be Bb q Bd Bh Bf E F K Bj v)) ∧
      (∀ v,Qf Bc Be Bb q Bd Bh Bf E F K Bj (F v) =
            F (Qf Bc Be Bb q Bd Bh Bf E F K Bj v)) ∧
      (∀ v,Qf Bc Be Bb q Bd Bh Bf E F K Bj (K v) =
            K (Qf Bc Be Bb q Bd Bh Bf E F K Bj v)) ∧
      (∀ v,Qf Bc Be Bb q Bd Bh Bf E F K Bj (Bj v) =
            Bj (Qf Bc Be Bb q Bd Bh Bf E F K Bj v)) ∧
      (∀ (l:Nat),0 < l ->
        Qc o Bb (Bb q q) l=o ->
        Qh z o Bc Bb (Bb q q) l=z ->
        (∀ v,Qa K l (E v)=E (Qa K l v)) ∧
        (∀ v,Qa K l (F v)=F (Qa K l v)) ∧
        (∀ v,Qa K l (K v)=K (Qa K l v)) ∧
        (∀ v,Qa K l (Bj v)=Bj (Qa K l v)) ∧
        (∀ v,K (Qa E l v)=Qa E l (K v)) ∧
        (∀ v,K (Qa F l v)=Qa F l (K v)) ∧
        (∀ v,Bf (Bc q (Be Bd))
                (Bh (Qa E l (F v)) (Bm (F (Qa E l v))))=zV) ∧
        (∀ v,Bf (Bc q (Be Bd))
                (Bh (E (Qa F l v)) (Bm (Qa F l (E v))))=zV))):=by
 intro R V z o Bc Be Bb q Bd zV Bh Bm Bf E F K Bj h M p; have B:=p.1
 refine ⟨Z75 h M p,Z86 h M p,Z85 h M p,Z84 h M p,Z78 h M p,
   λ l A hM hB => ?_⟩
 have hA:Bb (Bb q q) (Bb Bd Bd)=o:=Z42 h M; have hx:Qc o Bb (Bb Bd Bd) l=o:=by have k:=Z19 h (Z38 h M) l; rw[hM,Z6 h] at k; exact k
 obtain ⟨n,rfl⟩:∃ n,l=n+1:=⟨l-1,by omega⟩
 have h8:Qh z o Bc Bb (Bb Bd Bd) (n+1)=z:=by
  have k1:=Z39 h hA n; have k2:=Z19 h (Z38 h M) n; rw[hB] at k1; letI:=Z3 h; have ⟨G,D,H,J,I⟩:=Z7 h; simp only[D,J,I] at *
  grind
 refine ⟨λ v => ?_,λ v => ?_,λ v=>Z52 K (n+1) v,λ v=>Z90 p v (n+1),
   λ v => ?_,λ v => ?_,λ v => ?_,λ v => ?_⟩
 . rw[KnE p v,hM,Z5 B]
 . rw[KnF p v,hx,Z5 B]
 . rw[KEn h M p,hM,Z5 B]
 . rw[KFn h M p,hx,Z5 B]
 . rw[Z89 h M p v n,hB,h8,Z16 h,Z10 h B,Z10 h B,
     Z11 B]
 . rw[Z88 h M p v n,hB,h8,Z16 h,Z10 h B,Z10 h B,
     Z11 B]
end OMA.D142_307436
theorem OMA.solution : type_of% @OMA.S_mo_307436.main :=
 ⟨OMA.D142_307436.part1,OMA.D142_307436.part2,OMA.D142_307436.part3⟩
