import OMAStatements.S_mo_285581

namespace W
def sm (n : ℕ) (f : ℕ->ℚ) : ℚ := Nat.rec 0 (fun k acc => acc+f k) n
theorem bc {p : Prop} (h : ¬p->False) : p := Classical.byContradiction h
theorem sm_zero (f : ℕ->ℚ) : sm 0 f=0 := rfl
theorem sm_succ (n : ℕ) (f : ℕ->ℚ) : sm (n+1) f=sm n f+f n := rfl
theorem smc {n : ℕ} {f g : ℕ->ℚ} (h : ∀ t,t<n->f t=g t) : sm n f=sm n g := by
 induction n with
 | zero => rfl
 | succ n ih =>
  rw [sm_succ,sm_succ,ih (fun t ht => h t (by omega)),h n (by omega)]
theorem smz {n : ℕ} {f : ℕ->ℚ} (h : ∀ t,t<n->f t=0) : sm n f=0 := by
 induction n with
 | zero => rfl
 | succ n ih => rw [sm_succ,ih (fun t ht => h t (by omega)),h n (by omega)]; grind
theorem sm_add (n : ℕ) (f g : ℕ->ℚ) : sm n (fun t => f t+g t)=sm n f+sm n g := by
 induction n with
 | zero => simp only [sm_zero]; grind
 | succ n ih => rw [sm_succ,sm_succ,sm_succ,ih]; grind
theorem sm_sub (n : ℕ) (f g : ℕ->ℚ) : sm n (fun t => f t-g t)=sm n f-sm n g := by
 induction n with
 | zero => simp only [sm_zero]; grind
 | succ n ih => rw [sm_succ,sm_succ,sm_succ,ih]; grind
theorem sml (n : ℕ) (c : ℚ) (f : ℕ->ℚ) : sm n (fun t => c*f t)=c*sm n f := by
 induction n with
 | zero => simp only [sm_zero]; grind
 | succ n ih => rw [sm_succ,sm_succ,ih]; grind
theorem smr (n : ℕ) (c : ℚ) (f : ℕ->ℚ) : sm n (fun t => f t*c)=sm n f*c := by
 induction n with
 | zero => simp only [sm_zero]; grind
 | succ n ih => rw [sm_succ,sm_succ,ih]; grind
theorem sm_comm (n m : ℕ) (f : ℕ->ℕ->ℚ) :
  sm n (fun i => sm m (fun j => f i j))=sm m (fun j => sm n (fun i => f i j)) := by
 induction n with
 | zero => rw [sm_zero]; exact (smz (fun t _ => sm_zero _)).symm
 | succ n ih =>
  rw [sm_succ,ih]
  have : sm m (fun j => sm (n+1) (fun i => f i j))=sm m (fun j => sm n (fun i => f i j)+f n j) :=
   smc (fun t _ => sm_succ _ _)
  rw [this,sm_add]
theorem sm1 {n t0 : ℕ} {f : ℕ->ℚ} (h0 : t0<n) (h : ∀ t,t<n->t≠t0->f t=0) :
  sm n f=f t0 := by
 induction n with
 | zero => omega
 | succ n ih =>
  rw [sm_succ]
  by_cases hn : t0=n
  .
   subst hn
   rw [smz (fun t ht => h t (by omega) (by omega))]; grind
  .
   rw [ih (by omega) (fun t ht => h t (by omega)),h n (by omega) (fun e => hn e.symm)]; grind
theorem sm_extend {n m : ℕ} {f : ℕ->ℚ} (hnm : n≤m) (h : ∀ t,n≤t->t<m->f t=0) :
  sm n f=sm m f := by
 induction m with
 | zero =>
  have : n=0 := by omega
  subst this; rfl
 | succ m ih =>
  by_cases hn : n=m+1
  .
   subst hn; rfl
  .
   rw [sm_succ,← ih (by omega) (fun t h1 h2 => h t h1 (by omega)),h m (by omega) (by omega)]; grind
theorem sm_bound {m N : ℕ} (f : ℕ->ℚ) (h : m≤N) :
  sm m f=sm N (fun t => if t<m then f t else 0) := by
 rw [smc (g := fun t => if t<m then f t else 0) (fun t ht => by simp [ht])]
 exact sm_extend h (fun t h1 _ => by simp; omega)
theorem sm_shift_exact (n c : ℕ) (φ : ℕ->ℚ) :
  sm (n+c) (fun u => if c≤u then φ (u-c) else 0)=sm n φ := by
 induction n with
 | zero => simp only [Nat.zero_add,sm_zero]; exact smz (fun t ht => by simp; omega)
 | succ n ih =>
  rw [show n+1+c=(n+c)+1 by omega,sm_succ,ih,sm_succ]
  simp only [show c≤n+c from by omega,if_true,show n+c-c=n by omega]
theorem sm_shift (N c : ℕ) (φ : ℕ->ℚ) (h : ∀ t,N≤t+c->φ t=0) :
  sm N (fun u => if c≤u then φ (u-c) else 0)=sm N φ := by
 by_cases hc : c≤N
 .
  have e := sm_shift_exact (N-c) c φ
  rw [show N-c+c=N by omega] at e
  rw [e]; exact sm_extend (by omega) (fun t h1 _ => h t (by omega))
 .
  rw [smz (fun t ht => by simp; omega),smz (fun t ht => h t (by omega))]
theorem sss (n : ℕ) (f : ℕ->ℚ) : sm (n+1) f=f 0+sm n (fun t => f (t+1)) := by
 induction n with
 | zero => simp only [sm_succ,sm_zero]; grind
 | succ n ih => rw [sm_succ,ih,sm_succ]; grind
theorem sm_remove {n t0 : ℕ} (f : ℕ->ℚ) (h0 : t0<n+1) :
  sm (n+1) f=f t0+sm n (fun t => f (if t<t0 then t else t+1)) := by
 induction n generalizing t0 with
 | zero =>
  have : t0=0 := by omega
  subst this; simp only [sm_succ,sm_zero]; grind
 | succ n ih =>
  by_cases ht : t0=n+1
  .
   subst ht
   rw [sm_succ]
   have : sm (n+1) (fun t => f (if t<n+1 then t else t+1))=sm (n+1) f :=
    smc (fun t ht => by simp [ht])
   rw [this]; grind
  .
   rw [sm_succ,ih (t0 := t0) (by omega),sm_succ]
   simp only [show ¬ (n<t0) from by omega,if_false]; grind
end W
namespace W
theorem sm_lin2 (n : ℕ) (f g : ℕ->ℚ) (B : ℚ) :
  sm n (fun t => f t-g t*B)=sm n f-sm n g*B := by
 induction n with
 | zero => simp only [sm_zero]; grind
 | succ n ih => rw [sm_succ,sm_succ,sm_succ,ih]; grind
theorem elim {α : Type} (g : ℕ->α) : ∀ (M N : ℕ) (v : ℕ->α->ℚ),M<N ->
  (∀ idx x,idx<N->(∀ t,t<M->g t≠x)->v idx x=0) ->
  ∃ c : ℕ->ℚ,(∃ idx,idx<N∧c idx≠0)∧∀ x,sm N (fun idx => c idx*v idx x)=0 := by
 intro M
 induction M with
 | zero =>
  intro N v hN hv
  refine ⟨fun _ => 1,⟨0,hN,by grind⟩,fun x => smz (fun t ht => ?_)⟩
  rw [hv t x ht (fun t ht => absurd ht (Nat.not_lt_zero _))]; grind
 | succ M ih =>
  intro N v hN hv
  by_cases hA : ∀ idx,idx<N->v idx (g M)=0
  .
   apply ih N v (by omega)
   intro idx x hidx hx
   by_cases hxa : g M=x
   .
    subst hxa; exact hA idx hidx
   .
    exact hv idx x hidx (fun t ht => by
     by_cases htm : t=M
     .
      subst htm; exact hxa
     .
      exact hx t (by omega))
  .
   have : ∃ idx0,idx0<N∧v idx0 (g M)≠0 := by
    apply bc
    intro hne
    exact hA (fun idx hidx => bc (fun h => hne ⟨idx,hidx,h⟩))
   obtain ⟨i0,hi0,hv0⟩ := this
   let σ : ℕ->ℕ := fun t => if t<i0 then t else t+1
   let r : ℕ->ℚ := fun t => v (σ t) (g M) / v i0 (g M)
   let w : ℕ->α->ℚ := fun t x => v (σ t) x-r t*v i0 x
   obtain ⟨c',⟨t1,ht1,hc1⟩,hsum⟩ := ih (N-1) w (by omega) (by
    intro t x ht hx
    have hst : σ t<N := by simp only [σ]; split <;> omega
    by_cases hxa : g M=x
    .
     subst hxa
     simp only [w,r]
     grind
    .
     have h1 := hv (σ t) x hst (fun t' ht' => by
      by_cases htm : t'=M
      .
       subst htm; exact hxa
      .
       exact hx t' (by omega))
     have h2 := hv i0 x hi0 (fun t' ht' => by
      by_cases htm : t'=M
      .
       subst htm; exact hxa
      .
       exact hx t' (by omega))
     simp only [w,h1,h2]; grind)
   let c : ℕ->ℚ := fun idx => if idx=i0 then -(sm (N-1) (fun t => c' t*r t))
    else c' (if idx<i0 then idx else idx-1)
   refine ⟨c,⟨σ t1,?_,?_⟩,?_⟩
   .
    simp only [σ]; split <;> omega
   .
    simp only [c,σ]
    by_cases h : t1<i0
    .
     simp only [h,if_true,show t1≠i0 by omega,if_false]; exact hc1
    .
     simp only [h,if_false,show t1+1≠i0 by omega,show ¬ (t1+1<i0) by omega,
      show t1+1-1=t1 by omega]; exact hc1
   .
    intro x
    have hN1 : N=(N-1)+1 := by omega
    rw [hN1,sm_remove (t0 := i0) _ (by omega)]
    have hs := hsum x
    have e1 : sm (N-1) (fun t => c (σ t)*v (σ t) x)=sm (N-1) (fun t => c' t*v (σ t) x) := by
     apply smc; intro t _
     simp only [c,σ]
     by_cases h : t<i0
     .
      simp only [h,if_true,show t≠i0 by omega,if_false]
     .
      simp only [h,if_false,show t+1≠i0 by omega,show ¬ (t+1<i0) by omega,
       show t+1-1=t by omega]
    have e2 : sm (N-1) (fun t => c' t*w t x) =
      sm (N-1) (fun t => c' t*v (σ t) x)-sm (N-1) (fun t => c' t*r t)*v i0 x := by
     rw [← sm_lin2]; apply smc; intro t _; simp only [w]; grind
    have e3 : c i0=-(sm (N-1) (fun t => c' t*r t)) := by simp [c]
    show c i0*v i0 x+sm (N-1) (fun t => c (σ t)*v (σ t) x)=0
    rw [e1,e3]; rw [e2] at hs; grind
end W
namespace W
def it {α : Type} (n : ℕ) (f : α->α) (x : α) : α := Nat.rec x (fun _ acc => f acc) n
def Xs (F : ℕ->ℚ) (n : ℕ) : ℚ := match n with
 | 0 => 0
 | n+1 => F n
def Ds (F : ℕ->ℚ) (n : ℕ) : ℚ := ((n+1 : ℕ) : ℚ)*F (n+1)
def rf : ℕ->ℕ->ℚ
 | _,0 => 1
 | m,j+1 => ((m+1 : ℕ) : ℚ)*rf (m+1) j
theorem it_zero {α : Type} (f : α->α) (x : α) : it 0 f x=x := rfl
theorem it_succ {α : Type} (n : ℕ) (f : α->α) (x : α) : it (n+1) f x=f (it n f x) := rfl
theorem it_add {α : Type} (a b : ℕ) (f : α->α) (x : α) : it a f (it b f x)=it (a+b) f x := by
 induction a with
 | zero => rw [Nat.zero_add]; rfl
 | succ a ih => rw [it_succ,ih,Nat.succ_add]; rfl
theorem it_succ' {α : Type} (n : ℕ) (f : α->α) (x : α) : it (n+1) f x=it n f (f x) := by
 rw [← it_add n 1]; rfl
theorem it_X (i : ℕ) (G : ℕ->ℚ) (n : ℕ) : it i Xs G n=if i≤n then G (n-i) else 0 := by
 induction i generalizing n with
 | zero => simp only [Nat.zero_le,if_true,Nat.sub_zero]; rfl
 | succ i ih =>
  rw [it_succ]
  cases n with
  | zero => simp only [Xs]; simp
  | succ n =>
   simp only [Xs]; rw [ih]
   by_cases h : i≤n
   .
    simp only [h,if_true,show i+1≤n+1 by omega,show n+1-(i+1)=n-i by omega]
   .
    simp only [h,if_false,show ¬ (i+1≤n+1) by omega]
theorem it_D (j : ℕ) (G : ℕ->ℚ) (m : ℕ) : it j Ds G m=rf m j*G (m+j) := by
 induction j generalizing m G with
 | zero => simp only [rf,Nat.add_zero]; rw [it_zero]; grind
 | succ j ih =>
  rw [it_succ]
  simp only [Ds,rf]
  rw [ih,show m+1+j=m+(j+1) by omega]; grind
theorem it_X_lin (i : ℕ) (N : ℕ) (c : ℕ->ℚ) (H : ℕ->ℕ->ℚ) (n : ℕ) :
  it i Xs (fun m => sm N (fun t => c t*H t m)) n=sm N (fun t => c t*it i Xs (H t) n) := by
 rw [it_X]
 by_cases h : i≤n
 .
  simp only [h,if_true]; exact smc (fun t _ => by rw [it_X]; simp [h])
 .
  simp only [h,if_false]; exact (smz (fun t _ => by rw [it_X]; simp [h])).symm
theorem it_D_lin (j : ℕ) (N : ℕ) (c : ℕ->ℚ) (H : ℕ->ℕ->ℚ) (n : ℕ) :
  it j Ds (fun m => sm N (fun t => c t*H t m)) n=sm N (fun t => c t*it j Ds (H t) n) := by
 rw [it_D,← sml]
 exact smc (fun t _ => by rw [it_D]; grind)
theorem it_X_add (i : ℕ) (A B : ℕ->ℚ) (c : ℚ) (n : ℕ) :
  it i Xs (fun m => A m+c*B m) n=it i Xs A n+c*it i Xs B n := by
 rw [it_X,it_X,it_X]; split <;> grind
theorem it_D_add (j : ℕ) (A B : ℕ->ℚ) (c : ℚ) (n : ℕ) :
  it j Ds (fun m => A m+c*B m) n=it j Ds A n+c*it j Ds B n := by
 rw [it_D,it_D,it_D]; grind
theorem DXp (p : ℕ) (H : ℕ->ℚ) (n : ℕ) :
  Ds (it p Xs H) n=it p Xs (Ds H) n+(p : ℚ)*it (p-1) Xs H n := by
 cases p with
 | zero => simp only [it_zero]; grind
 | succ p =>
  simp only [Ds]; rw [it_X,it_X,it_X,show p+1-1=p by omega]
  simp only [Ds]
  by_cases h1 : p+1≤n
  .
   simp only [show p+1≤n+1 by omega,h1,show p≤n by omega,if_true,
    show n+1-(p+1)=n-p by omega]
   rw [show n-(p+1)+1=n-p by omega]
   have e : ((n+1 : ℕ) : ℚ)=((n-p : ℕ) : ℚ)+((p+1 : ℕ) : ℚ) := by
    rw [← Rat.natCast_add]; congr 1; omega
   rw [e]; grind
  .
   by_cases h2 : p=n
   .
    subst h2
    simp only [Nat.le_refl,if_true,h1,if_false,Nat.sub_self]; grind
   .
    simp only [show ¬ (p+1≤n+1) by omega,h1,show ¬ (p≤n) by omega,if_false]; grind
theorem choose_zero_right (n : ℕ) : Nat.choose n 0=1 := by cases n <;> rfl
theorem choose_zero_succ (k : ℕ) : Nat.choose 0 (k+1)=0 := rfl
theorem choose_succ_succ (n k : ℕ) : Nat.choose (n+1) (k+1)=Nat.choose n k+Nat.choose n (k+1) := rfl
theorem fact_succ (n : ℕ) : Nat.factorial (n+1)=(n+1)*Nat.factorial n := rfl
theorem fact_zero : Nat.factorial 0=1 := rfl
theorem choose_lt : ∀ (n k : ℕ),n<k->Nat.choose n k=0 := by
 intro n
 induction n with
 | zero => intro k hk; cases k with
  | zero => omega
  | succ k => rfl
 | succ n ih => intro k hk; cases k with
  | zero => omega
  | succ k => rw [choose_succ_succ,ih k (by omega),ih (k+1) (by omega)]
theorem choose_one (n : ℕ) : Nat.choose n 1=n := by
 induction n with
 | zero => rfl
 | succ n ih => rw [choose_succ_succ,ih,choose_zero_right]; omega
theorem succ_mul_choose : ∀ (q t : ℕ),(t+1)*Nat.choose (q+1) (t+1)=(q+1)*Nat.choose q t := by
 intro q
 induction q with
 | zero => intro t; cases t with
  | zero => rfl
  | succ t => rw [choose_succ_succ]; simp only [choose_zero_succ]; omega
 | succ q ih => intro t; cases t with
  | zero => rw [choose_one,choose_zero_right]; omega
  | succ t =>
   have h1 := ih t
   have h2 := ih (t+1)
   have p1 := choose_succ_succ (q+1) (t+1)
   have p2 := choose_succ_succ q t
   rw [p1]; grind
theorem absorb (p t : ℕ) : (t+1)*Nat.choose p (t+1)=p*Nat.choose (p-1) t := by
 cases p with
 | zero => rw [choose_zero_succ]; omega
 | succ q => rw [succ_mul_choose,show q+1-1=q by omega]
def K (j p s : ℕ) : ℚ := ((Nat.factorial s*Nat.choose j s*Nat.choose p s : ℕ) : ℚ)
theorem K_zero (j p : ℕ) : K j p 0=1 := by
 simp only [K,fact_zero,choose_zero_right]; rfl
theorem K_top (j p : ℕ) : K j p (j+1)=0 := by
 simp only [K,choose_lt j (j+1) (by omega),Nat.mul_zero,Nat.zero_mul]; rfl
theorem K_succ (j p t : ℕ) : K (j+1) p (t+1)=K j p (t+1)+(p : ℚ)*K j (p-1) t := by
 simp only [K]
 have e : Nat.factorial (t+1)*Nat.choose (j+1) (t+1)*Nat.choose p (t+1) =
   Nat.factorial (t+1)*Nat.choose j (t+1)*Nat.choose p (t+1) +
    p*(Nat.factorial t*Nat.choose j t*Nat.choose (p-1) t) := by
  rw [choose_succ_succ,fact_succ]
  have := absorb p t
  grind
 rw [e,Rat.natCast_add,Rat.natCast_mul (p)]
theorem DjXp : ∀ (j p : ℕ) (H : ℕ->ℚ) (n : ℕ),
  it j Ds (it p Xs H) n=sm (j+1) (fun s => K j p s*it (p-s) Xs (it (j-s) Ds H) n) := by
 intro j
 induction j with
 | zero => intro p H n; simp only [sm_succ,sm_zero,K_zero,Nat.sub_zero]; rw [it_zero,it_zero]; grind
 | succ j ih =>
  intro p H n
  rw [it_succ']
  have hf : Ds (it p Xs H)=fun m => it p Xs (Ds H) m+(p : ℚ)*it (p-1) Xs H m := by
   funext m; exact DXp p H m
  rw [hf,it_D_add,ih,ih]
  rw [sss (j+1)]
  rw [K_zero,Nat.sub_zero,Nat.sub_zero]
  have e1 : sm (j+1) (fun t => K (j+1) p (t+1)*it (p-(t+1)) Xs (it (j+1-(t+1)) Ds H) n)
   =sm (j+1) (fun t => K j p (t+1)*it (p-(t+1)) Xs (it (j-(t+1)) Ds (Ds H)) n)
    +(p : ℚ)*sm (j+1) (fun t => K j (p-1) t*it (p-1-t) Xs (it (j-t) Ds H) n) := by
   rw [← sml,← sm_add]
   apply smc; intro t ht
   rw [K_succ]
   by_cases htj : t=j
   .
    subst htj
    rw [K_top]; simp only [Nat.sub_self,show p-(t+1)=p-1-t by omega]; grind
   .
    rw [show j+1-(t+1)=(j-(t+1))+1 by omega,← it_succ' (j-(t+1)) Ds H,
     show p-(t+1)=p-1-t by omega,show j-(t+1)+1=j-t by omega]; grind
  rw [e1,sss j (fun s => K j p s*it (p-s) Xs (it (j-s) Ds (Ds H)) n),K_zero,
   Nat.sub_zero,Nat.sub_zero,it_succ' j Ds H]
  have e2 : sm j (fun t => K j p (t+1)*it (p-(t+1)) Xs (it (j-(t+1)) Ds (Ds H)) n)
   =sm (j+1) (fun t => K j p (t+1)*it (p-(t+1)) Xs (it (j-(t+1)) Ds (Ds H)) n) := by
   rw [sm_succ,K_top]; grind
  rw [e2]; grind
theorem L1 (i j p q : ℕ) (G : ℕ->ℚ) (n : ℕ) :
  it i Xs (it j Ds (it p Xs (it q Ds G))) n =
   sm (j+1) (fun s => K j p s*it (i+(p-s)) Xs (it (j-s+q) Ds G) n) := by
 have hf : it j Ds (it p Xs (it q Ds G)) =
   fun m => sm (j+1) (fun s => K j p s*it (p-s) Xs (it (j-s) Ds (it q Ds G)) m) := by
  funext m; exact DjXp j p _ m
 rw [hf,it_X_lin]
 exact smc (fun s _ => by rw [it_add,it_add])
end W
namespace W
def act (k : ℕ) (P : ℕ->ℕ->ℚ) (F : ℕ->ℚ) (n : ℕ) : ℚ :=
 sm (k+1) (fun i => sm (k+1-i) (fun j => P i j*(it i Xs (it j Ds F)) n))
def mul (a b : ℕ) (P Q : ℕ->ℕ->ℚ) (u v : ℕ) : ℚ :=
 sm (a+1) (fun i =>
  sm (a+1-i) (fun j =>
   sm (j+1) (fun s =>
    if i≤u∧j≤v+s∧(u+s-i)+(v+s-j)≤b then
     K j (u+s-i) s*P i j*Q (u+s-i) (v+s-j)
    else 0)))
theorem part1a (F : ℕ->ℚ) (n : ℕ) : Ds (Xs F) n-Xs (Ds F) n=F n := by
 cases n with
 | zero => simp only [Ds,Xs]; grind
 | succ n => simp only [Ds,Xs]; grind
theorem part1b (a b : ℕ) (P Q : ℕ->ℕ->ℚ) : ∀ u v,a+b<u+v->mul a b P Q u v=0 := by
 intro u v huv
 apply smz; intro i hi
 apply smz; intro j hj
 apply smz; intro s hs
 rw [if_neg]; omega
theorem Mo_sum (i j N : ℕ) (H : ℕ->ℕ->ℚ) (n : ℕ) :
  it i Xs (it j Ds (fun m => sm N (fun t => H t m))) n=sm N (fun t => it i Xs (it j Ds (H t)) n) := by
 rw [it_X]
 by_cases h : i≤n
 .
  simp only [h,if_true]; rw [it_D,← sml]; apply smc; intro t _; rw [it_X,it_D]; simp [h]
 .
  simp only [h,if_false]; symm; apply smz; intro t _; rw [it_X]; simp [h]
theorem Mo_smul (i j : ℕ) (c : ℚ) (H : ℕ->ℚ) (n : ℕ) :
  it i Xs (it j Ds (fun m => c*H m)) n=c*it i Xs (it j Ds H) n := by
 rw [it_X,it_X,it_D,it_D]; split <;> grind
theorem sm_ite (N : ℕ) (A : Prop) [Decidable A] (f : ℕ->ℚ) :
  sm N (fun t => if A then f t else 0)=if A then sm N f else 0 := by
 by_cases h : A
 .
  simp only [h,if_true]
 .
  simp only [h,if_false]; exact smz (fun _ _ => rfl)
theorem sm_in3 (n1 n2 n3 n4 : ℕ) (f : ℕ->ℕ->ℕ->ℕ->ℚ) :
  sm n1 (fun x => sm n2 (fun a => sm n3 (fun b => sm n4 (fun c => f x a b c)))) =
  sm n2 (fun a => sm n3 (fun b => sm n4 (fun c => sm n1 (fun x => f x a b c)))) := by
 rw [sm_comm]
 apply smc; intro a _
 rw [sm_comm]
 apply smc; intro b _
 rw [sm_comm]
def Psi (b : ℕ) (P Q : ℕ->ℕ->ℚ) (F : ℕ->ℚ) (n i j s p q : ℕ) : ℚ :=
 if s≤p∧p+q≤b then
  K j p s*P i j*Q p q*it (i+(p-s)) Xs (it (j-s+q) Ds F) n else 0
def Lam (a b : ℕ) (P Q : ℕ->ℕ->ℚ) (F : ℕ->ℚ) (n : ℕ) (u v i j s : ℕ) : ℚ :=
  if v<a+b+1-u∧i<a+1∧j<a+1-i∧s<j+1 then
   (if i≤u∧j≤v+s∧(u+s-i)+(v+s-j)≤b then
     K j (u+s-i) s*P i j*Q (u+s-i) (v+s-j)
    else 0)*it u Xs (it v Ds F) n
  else 0
def Gam (a b : ℕ) (P Q : ℕ->ℕ->ℚ) (F : ℕ->ℚ) (n : ℕ) (i j s p q : ℕ) : ℚ :=
 if i<a+1∧j<a+1-i∧p<b+1∧q<b+1-p∧s<j+1 then
  P i j*(Q p q*(K j p s*it (i+(p-s)) Xs (it (j-s+q) Ds F) n)) else 0
theorem hL (a b : ℕ) (P Q : ℕ->ℕ->ℚ) (F : ℕ->ℚ) (n : ℕ) : act (a+b) (mul a b P Q) F n =
   sm (a+b+1) (fun u => sm (a+b+1) (fun v => sm (a+b+1) (fun i => sm (a+b+1) (fun j =>
    sm (a+b+1) (fun s => Lam a b P Q F n u v i j s))))) := by
  unfold act
  apply smc; intro u hu
  rw [sm_bound _ (show a+b+1-u≤a+b+1 by omega)]
  apply smc; intro v _
  by_cases hv : v<a+b+1-u
  .
   simp only [hv,if_true]
   unfold mul
   rw [← smr,sm_bound _ (show a+1≤a+b+1 by omega)]
   apply smc; intro i _
   by_cases hi : i<a+1
   .
    simp only [hi,if_true]
    rw [← smr,sm_bound _ (show a+1-i≤a+b+1 by omega)]
    apply smc; intro j _
    by_cases hj : j<a+1-i
    .
     simp only [hj,if_true]
     rw [← smr,sm_bound _ (show j+1≤a+b+1 by omega)]
     apply smc; intro s _
     by_cases hs : s<j+1
     .
      simp only [hs,if_true,Lam,hv,hi,hj,true_and]
     .
      rw [if_neg hs]; simp only [Lam]; rw [if_neg (by omega)]
    .
     simp only [hj,if_false]; symm
     exact smz (fun j' _ => by
      simp only [Lam]; rw [if_neg (by omega)])
   .
    simp only [hi,if_false]
    symm; apply smz; intro j _; apply smz; intro s _
    simp only [Lam]; rw [if_neg (by omega)]
  .
   simp only [hv,if_false]
   symm; apply smz; intro i _; apply smz; intro j _; apply smz; intro s _
   simp only [Lam]; rw [if_neg (by omega)]
theorem hR (a b : ℕ) (P Q : ℕ->ℕ->ℚ) (F : ℕ->ℚ) (n : ℕ) : act a P (act b Q F) n =
   sm (a+b+1) (fun i => sm (a+b+1) (fun j => sm (a+b+1) (fun s => sm (a+b+1) (fun p =>
    sm (a+b+1) (fun q => Gam a b P Q F n i j s p q))))) := by
 have step : act a P (act b Q F) n =
   sm (a+b+1) (fun i => sm (a+b+1) (fun j => sm (a+b+1) (fun p => sm (a+b+1) (fun q =>
    sm (a+b+1) (fun s => Gam a b P Q F n i j s p q))))) := by
  unfold act
  rw [sm_bound _ (show a+1≤a+b+1 by omega)]
  apply smc; intro i _
  by_cases hi : i<a+1
  .
   simp only [hi,if_true]
   rw [sm_bound _ (show a+1-i≤a+b+1 by omega)]
   apply smc; intro j _
   by_cases hj : j<a+1-i
   .
    simp only [hj,if_true]
    have e0 : (fun m => sm (b+1) (fun p => sm (b+1-p) (fun q => Q p q*it p Xs (it q Ds F) m)))
     =fun m => sm (b+1) (fun p => (fun p m => sm (b+1-p) (fun q => Q p q*it p Xs (it q Ds F) m)) p m) := rfl
    rw [e0,Mo_sum,← sml,sm_bound _ (show b+1≤a+b+1 by omega)]
    apply smc; intro p _
    by_cases hp : p<b+1
    .
     simp only [hp,if_true]
     have e1 : (fun m => sm (b+1-p) (fun q => Q p q*it p Xs (it q Ds F) m))
      =fun m => sm (b+1-p) (fun q => (fun q m => Q p q*it p Xs (it q Ds F) m) q m) := rfl
     rw [e1,Mo_sum,← sml,sm_bound _ (show b+1-p≤a+b+1 by omega)]
     apply smc; intro q _
     by_cases hq : q<b+1-p
     .
      simp only [hq,if_true]
      rw [Mo_smul,L1,← sml,← sml,sm_bound _ (show j+1≤a+b+1 by omega)]
      apply smc; intro s _
      by_cases hs : s<j+1
      .
       simp only [hs,if_true,Gam,hi,hj,hp,hq,true_and]
      .
       rw [if_neg hs]; simp only [Gam]; rw [if_neg (by omega)]
     .
      rw [if_neg hq]; symm; apply smz; intro s _; simp only [Gam]; rw [if_neg (by omega)]
    .
     rw [if_neg hp]; symm; apply smz; intro q _; apply smz; intro s _
     simp only [Gam]; rw [if_neg (by omega)]
   .
    rw [if_neg hj]; symm; apply smz; intro p _; apply smz; intro q _
    apply smz; intro s _
    simp only [Gam]; rw [if_neg (by omega)]
  .
   rw [if_neg hi]; symm; apply smz; intro j _; apply smz; intro p _
   apply smz; intro q _; apply smz; intro s _
   simp only [Gam]; rw [if_neg (by omega)]
 rw [step]
 apply smc; intro i _; apply smc; intro j _
 rw [smc (fun p _ => sm_comm (a+b+1) (a+b+1) (fun q s => Gam a b P Q F n i j s p q))]
 rw [sm_comm]
end W
namespace W
theorem Psi_zero (b : ℕ) (P Q : ℕ->ℕ->ℚ) (F : ℕ->ℚ) (n i j s p q : ℕ) (h : b<p+q) :
  Psi b P Q F n i j s p q=0 := by
 simp only [Psi]; rw [if_neg (by omega)]
theorem ijs (a b : ℕ) (P Q : ℕ->ℕ->ℚ) (F : ℕ->ℚ) (n i j s : ℕ) :
  sm (a+b+1) (fun u => sm (a+b+1) (fun v => Lam a b P Q F n u v i j s)) =
  sm (a+b+1) (fun p => sm (a+b+1) (fun q => Gam a b P Q F n i j s p q)) := by
 by_cases hout : i<a+1∧j<a+1-i∧s<j+1
 .
  obtain ⟨hi,hj,hs⟩ := hout
  have hl1 : sm (a+b+1) (fun u => sm (a+b+1) (fun v => Lam a b P Q F n u v i j s)) =
    sm (a+b+1) (fun u => if i≤u then
     sm (a+b+1) (fun v => if j-s≤v then Psi b P Q F n i j s (u-i+s) (v-(j-s)) else 0)
     else 0) := by
   apply smc; intro u _
   by_cases hu : i≤u
   .
    rw [if_pos hu]
    apply smc; intro v _
    by_cases hv : j-s≤v
    .
     rw [if_pos hv]
     obtain ⟨x,rfl⟩ : ∃ x,u=i+x := ⟨u-i,by omega⟩
     obtain ⟨y,rfl⟩ : ∃ y,v=(j-s)+y := ⟨v-(j-s),by omega⟩
     have e1 : i+x+s-i=x+s := by omega
     have e2 : j-s+y+s-j=y := by omega
     have e3 : i+x-i+s=x+s := by omega
     have e4 : j-s+y-(j-s)=y := by omega
     have e5 : x+s-s=x := by omega
     simp only [Lam,Psi]
     rw [e1,e2,e3,e4,e5]
     by_cases hb : x+s+y≤b
     .
      rw [if_pos (show j-s+y<a+b+1-(i+x)∧i<a+1∧j<a+1-i∧s<j+1 by omega),
       if_pos (show i≤i+x∧j≤j-s+y+s∧x+s+y≤b by omega),
       if_pos (show s≤x+s∧x+s+y≤b by omega)]
     .
      rw [if_neg (show ¬ (s≤x+s∧x+s+y≤b) by omega)]
      by_cases hc : j-s+y<a+b+1-(i+x)∧i<a+1∧j<a+1-i∧s<j+1
      .
       rw [if_pos hc,if_neg (show ¬ (i≤i+x∧j≤j-s+y+s∧x+s+y≤b) by omega)]; grind
      .
       rw [if_neg hc]
    .
     rw [if_neg hv]; simp only [Lam]
     by_cases hc : v<a+b+1-u∧i<a+1∧j<a+1-i∧s<j+1
     .
      rw [if_pos hc,if_neg (show ¬ (i≤u∧j≤v+s∧u+s-i+(v+s-j)≤b) by omega)]; grind
     .
      rw [if_neg hc]
   .
    rw [if_neg hu]; apply smz; intro v _; simp only [Lam]
    by_cases hc : v<a+b+1-u∧i<a+1∧j<a+1-i∧s<j+1
    .
     rw [if_pos hc,if_neg (show ¬ (i≤u∧j≤v+s∧u+s-i+(v+s-j)≤b) by omega)]; grind
    .
     rw [if_neg hc]
  have hl2 : sm (a+b+1) (fun u => if i≤u then
     sm (a+b+1) (fun v => if j-s≤v then Psi b P Q F n i j s (u-i+s) (v-(j-s)) else 0)
     else 0) =
    sm (a+b+1) (fun u => if i≤u then
     (fun x => sm (a+b+1) (fun y => Psi b P Q F n i j s (x+s) y)) (u-i) else 0) := by
   apply smc; intro u _
   by_cases hu : i≤u
   .
    rw [if_pos hu,if_pos hu]
    exact sm_shift (a+b+1) (j-s) (fun y => Psi b P Q F n i j s (u-i+s) y)
     (fun y hy => Psi_zero _ _ _ _ _ _ _ _ _ _ (by omega))
   .
    rw [if_neg hu,if_neg hu]
  have hl3 := sm_shift (a+b+1) i (fun x => sm (a+b+1) (fun y => Psi b P Q F n i j s (x+s) y))
   (fun x hx => smz (fun y _ => Psi_zero _ _ _ _ _ _ _ _ _ _ (by omega)))
  have hr1 : sm (a+b+1) (fun p => sm (a+b+1) (fun q => Gam a b P Q F n i j s p q)) =
    sm (a+b+1) (fun p => if s≤p then
     (fun x => sm (a+b+1) (fun y => Psi b P Q F n i j s (x+s) y)) (p-s) else 0) := by
   apply smc; intro p _
   by_cases hp : s≤p
   .
    rw [if_pos hp]
    show _=sm (a+b+1) (fun y => Psi b P Q F n i j s (p-s+s) y)
    rw [show p-s+s=p by omega]
    apply smc; intro q _
    simp only [Gam,Psi]
    by_cases hb : p+q≤b
    .
     rw [if_pos (show i<a+1∧j<a+1-i∧p<b+1∧q<b+1-p∧s<j+1 by omega),
      if_pos (show s≤p∧p+q≤b by omega)]; grind
    .
     rw [if_neg (show ¬ (i<a+1∧j<a+1-i∧p<b+1∧q<b+1-p∧s<j+1) by omega),
      if_neg (show ¬ (s≤p∧p+q≤b) by omega)]
   .
    rw [if_neg hp]; apply smz; intro q _
    simp only [Gam]
    have hK : K j p s=0 := by
     simp only [K,choose_lt p s (by omega),Nat.mul_zero]; rfl
    split
    .
     rw [hK]; grind
    .
     rfl
  have hr2 := sm_shift (a+b+1) s (fun x => sm (a+b+1) (fun y => Psi b P Q F n i j s (x+s) y))
   (fun x hx => smz (fun y _ => Psi_zero _ _ _ _ _ _ _ _ _ _ (by omega)))
  rw [hl1,hl2,hl3,hr1,hr2]
 .
  rw [smz (fun u _ => smz (fun v _ => by simp only [Lam]; rw [if_neg (by omega)])),
   smz (fun p _ => smz (fun q _ => by simp only [Gam]; rw [if_neg (by omega)]))]
theorem part1c (a b : ℕ) (P Q : ℕ->ℕ->ℚ) (F : ℕ->ℚ) (n : ℕ) :
  act (a+b) (mul a b P Q) F n=act a P (act b Q F) n := by
 rw [hL,hR]
 have e : ∀ u,sm (a+b+1) (fun v => sm (a+b+1) (fun i => sm (a+b+1) (fun j =>
    sm (a+b+1) (fun s => Lam a b P Q F n u v i j s)))) =
   sm (a+b+1) (fun i => sm (a+b+1) (fun j => sm (a+b+1) (fun s =>
    sm (a+b+1) (fun v => Lam a b P Q F n u v i j s)))) := fun u => sm_in3 _ _ _ _ _
 rw [smc (fun u _ => e u),sm_in3]
 apply smc; intro i _; apply smc; intro j _; apply smc; intro s _
 exact ijs a b P Q F n i j s
end W
namespace W
theorem exists_max (R : ℕ->Prop) : ∀ N,(∃ x,x≤N∧R x) ->
  ∃ x,x≤N∧R x∧∀ y,y≤N->R y->y≤x := by
 intro N
 induction N with
 | zero =>
  intro ⟨x,hx,hr⟩
  refine ⟨x,hx,hr,fun y hy _ => by omega⟩
 | succ N ih =>
  intro ⟨x,hx,hr⟩
  by_cases hN : R (N+1)
  .
   exact ⟨N+1,Nat.le_refl _,hN,fun y hy _ => hy⟩
  .
   have hxN : x≤N := by
    by_cases h : x=N+1
    .
     subst h; exact absurd hr hN
    .
     omega
   obtain ⟨z,hz,hrz,hmax⟩ := ih ⟨x,hxN,hr⟩
   refine ⟨z,by omega,hrz,fun y hy hry => ?_⟩
   by_cases h : y=N+1
   .
    subst h; exact absurd hry hN
   .
    exact hmax y (by omega) hry
theorem exists_min (R : ℕ->Prop) : ∀ N,(∃ x,x≤N∧R x) ->
  ∃ x,R x∧∀ y,y<x->¬ R y := by
 intro N
 induction N with
 | zero =>
  intro ⟨x,hx,hr⟩
  have : x=0 := by omega
  subst this; exact ⟨0,hr,fun y hy => by omega⟩
 | succ N ih =>
  intro ⟨x,hx,hr⟩
  by_cases h : ∃ y,y≤N∧R y
  .
   exact ih h
  .
   refine ⟨x,hr,fun y hy hry => h ⟨y,by omega,hry⟩⟩
theorem lead (a : ℕ) (P : ℕ->ℕ->ℚ) (h : ∃ i j,i+j≤a∧P i j≠0) :
  ∃ d i0,d≤a∧i0≤d∧P i0 (d-i0)≠0 ∧
   (∀ i j,i+j≤a->P i j≠0->i+j≤d) ∧
   (∀ i,i≤d->P i (d-i)≠0->i≤i0) := by
 obtain ⟨i1,j1,h1,h2⟩ := h
 obtain ⟨d,hd,⟨i2,hi2,hP2⟩,hmax⟩ := exists_max (fun d => ∃ i,i≤d∧P i (d-i)≠0) a
  ⟨i1+j1,h1,i1,by omega,by rw [show i1+j1-i1=j1 by omega]; exact h2⟩
 obtain ⟨i0,hi0,hP0,hmax2⟩ := exists_max (fun i => P i (d-i)≠0) d ⟨i2,hi2,hP2⟩
 refine ⟨d,i0,hd,hi0,hP0,fun i j hij hP => ?_,fun i hi hP => hmax2 i hi hP⟩
 exact hmax (i+j) hij ⟨i,by omega,by rw [show i+j-i=j by omega]; exact hP⟩
theorem part1d (a b : ℕ) (P Q : ℕ->ℕ->ℚ)
  (hP : ∃ i j,i+j≤a∧P i j≠0) (hQ : ∃ i j,i+j≤b∧Q i j≠0) :
  ∃ u v,u+v≤a+b∧mul a b P Q u v≠0 := by
 obtain ⟨d,i0,hd,hi0,hP0,hA,hB⟩ := lead a P hP
 obtain ⟨e,p0,he,hp0,hQ0,hAQ,hBQ⟩ := lead b Q hQ
 refine ⟨i0+p0,(d-i0)+(e-p0),by omega,?_⟩
 have key : ∀ i j s,i<a+1->j<a+1-i->s<j+1 ->
   (if i≤i0+p0∧j≤(d-i0)+(e-p0)+s ∧
     (i0+p0+s-i)+((d-i0)+(e-p0)+s-j)≤b then
    K j (i0+p0+s-i) s*P i j*Q (i0+p0+s-i) ((d-i0)+(e-p0)+s-j) else 0)≠0 ->
   i=i0∧j=d-i0∧s=0 := by
  intro i j s hi hj hs hne
  by_cases hc : i≤i0+p0∧j≤(d-i0)+(e-p0)+s ∧
     (i0+p0+s-i)+((d-i0)+(e-p0)+s-j)≤b
  .
   rw [if_pos hc] at hne
   have hPij : P i j≠0 := fun h0 => hne (by rw [h0]; grind)
   have hQij : Q (i0+p0+s-i) ((d-i0)+(e-p0)+s-j)≠0 := fun h0 => hne (by rw [h0]; grind)
   have h1 := hA i j (by omega) hPij
   have h2 := hAQ _ _ hc.2.2 hQij
   have hs0 : s=0 := by omega
   have hij : i+j=d := by omega
   subst hs0
   have h3 := hB i (by omega) (by rw [show d-i=j by omega]; exact hPij)
   have h4 := hBQ (i0+p0+0-i) (by omega)
    (by rw [show e-(i0+p0+0-i)=d-i0+(e-p0)+0-j by omega]; exact hQij)
   refine ⟨by omega,by omega,rfl⟩
  .
   rw [if_neg hc] at hne; exact absurd rfl hne
 unfold mul
 rw [sm1 (t0 := i0) (by omega)]
 .
  rw [sm1 (t0 := d-i0) (by omega)]
  .
   rw [sm1 (t0 := 0) (by omega)]
   .
    rw [if_pos (by omega)]
    simp only [Nat.add_zero,show i0+p0-i0=p0 by omega,show d-i0+(e-p0)-(d-i0)=e-p0 by omega,
     K_zero]
    intro h0
    have : P i0 (d-i0)*Q p0 (e-p0)=0 := by
     grind
    rcases Rat.mul_eq_zero.mp this with h | h
    .
     exact hP0 h
    .
     exact hQ0 h
   .
    intro s hs hs0
    exact bc (fun hne => absurd (key i0 (d-i0) s (by omega) (by omega) hs hne).2.2 hs0)
  .
   intro j hj hj0
   apply smz; intro s hs
   exact bc (fun hne => absurd (key i0 j s (by omega) hj hs hne).2.1 hj0)
 .
  intro i hi hi0'
  apply smz; intro j hj; apply smz; intro s hs
  exact bc (fun hne => absurd (key i j s hi hj hs hne).1 hi0')
theorem part2a (F : ℕ->ℚ) (hF : ∃ n,F n≠0) (k : ℕ) :
  ¬ (∃ c : ℕ->ℚ,(∃ idx,idx<k+1∧c idx≠0) ∧
    ∀ n : ℕ,sm (k+1) (fun idx => c idx*it idx Xs F n)=0) := by
 intro ⟨c,⟨i1,hi1,hc1⟩,hsum⟩
 obtain ⟨n1,hn1⟩ := hF
 obtain ⟨n0,hn0,hmin⟩ := exists_min (fun n => F n≠0) n1 ⟨n1,Nat.le_refl _,hn1⟩
 obtain ⟨i0,hi0,hmin2⟩ := exists_min (fun i => i<k+1∧c i≠0) i1 ⟨i1,Nat.le_refl _,hi1,hc1⟩
 have h := hsum (n0+i0)
 rw [sm1 (t0 := i0) hi0.1] at h
 .
  rw [it_X,if_pos (by omega),show n0+i0-i0=n0 by omega] at h
  rcases Rat.mul_eq_zero.mp h with h' | h'
  .
   exact hi0.2 h'
  .
   exact hn0 h'
 .
  intro t ht hti
  by_cases hlt : t<i0
  .
   have : c t=0 := bc (fun hne => hmin2 t hlt ⟨ht,hne⟩)
   rw [this]; grind
  .
   rw [it_X]
   by_cases hle : t≤n0+i0
   .
    rw [if_pos hle]
    have : F (n0+i0-t)=0 := bc (fun hne => hmin (n0+i0-t) (by omega) hne)
    rw [this]; grind
   .
    rw [if_neg hle]; grind
end W
namespace W
theorem sm_split (m n : ℕ) (f : ℕ->ℚ) : sm (m+n) f=sm m f+sm n (fun t => f (m+t)) := by
 induction n with
 | zero => rw [Nat.add_zero,sm_zero]; grind
 | succ n ih => rw [← Nat.add_assoc,sm_succ,ih,sm_succ]; grind
theorem act_congr (k : ℕ) (R R' : ℕ->ℕ->ℚ) (F : ℕ->ℚ) (n : ℕ) (h : ∀ x y,R x y=R' x y) :
  act k R F n=act k R' F n := by
 have : R=R' := by funext x y; exact h x y
 rw [this]
theorem act_lin (k N : ℕ) (c : ℕ->ℚ) (R : ℕ->ℕ->ℕ->ℚ) (F : ℕ->ℚ) (n : ℕ) :
  act k (fun x y => sm N (fun t => c t*R t x y)) F n=sm N (fun t => c t*act k (R t) F n) := by
 unfold act
 have e1 : ∀ i,sm (k+1-i) (fun j => sm N (fun t => c t*R t i j)*it i Xs (it j Ds F) n) =
   sm N (fun t => sm (k+1-i) (fun j => c t*(R t i j*it i Xs (it j Ds F) n))) := by
  intro i
  rw [← sm_comm]
  apply smc; intro j _
  rw [← smr]; apply smc; intro t _; grind
 rw [smc (fun i _ => e1 i),sm_comm]
 apply smc; intro t _
 rw [← sml]; apply smc; intro i _
 rw [← sml]
theorem act_trunc (k : ℕ) (R : ℕ->ℕ->ℚ) (F : ℕ->ℚ) (n : ℕ) :
  act k (fun x y => if x+y≤k then R x y else 0) F n=act k R F n := by
 unfold act
 apply smc; intro i hi; apply smc; intro j hj
 show (if i+j≤k then R i j else 0)*_=_
 rw [if_pos (by omega)]
theorem act_zero_fun (k : ℕ) (R : ℕ->ℕ->ℚ) (n : ℕ) : act k R (fun _ => 0) n=0 := by
 unfold act
 apply smz; intro i _; apply smz; intro j _
 rw [it_X]; split
 .
  rw [it_D]; grind
 .
  grind
theorem act_zero_op (k : ℕ) (R : ℕ->ℕ->ℚ) (F : ℕ->ℚ) (n : ℕ) (h : ∀ x y,R x y=0) : act k R F n=0 := by
 unfold act
 apply smz; intro i _; apply smz; intro j _
 rw [h]; grind
theorem mul_lin_left (a b N : ℕ) (c : ℕ->ℚ) (E : ℕ->ℕ->ℕ->ℚ) (Q : ℕ->ℕ->ℚ) (u v : ℕ) :
  mul a b (fun i j => sm N (fun t => c t*E t i j)) Q u v=sm N (fun t => c t*mul a b (E t) Q u v) := by
 unfold mul
 have e1 : ∀ i j s,(if i≤u∧j≤v+s∧(u+s-i)+(v+s-j)≤b then
     K j (u+s-i) s*sm N (fun t => c t*E t i j)*Q (u+s-i) (v+s-j) else 0) =
   sm N (fun t => c t*(if i≤u∧j≤v+s∧(u+s-i)+(v+s-j)≤b then
     K j (u+s-i) s*E t i j*Q (u+s-i) (v+s-j) else 0)) := by
  intro i j s
  by_cases hc : i≤u∧j≤v+s∧(u+s-i)+(v+s-j)≤b
  .
   rw [if_pos hc,← sml,← smr]
   apply smc; intro t _; rw [if_pos hc]; grind
  .
   rw [if_neg hc]; symm; apply smz; intro t _; rw [if_neg hc]; grind
 rw [smc (fun i _ => smc (fun j _ => smc (fun s _ => e1 i j s)))]
 rw [smc (fun i _ => smc (fun j _ => sm_comm _ _ _))]
 rw [smc (fun i _ => sm_comm _ _ _)]
 rw [sm_comm]
 apply smc; intro t _
 rw [← sml]; apply smc; intro i _
 rw [← sml]; apply smc; intro j _
 rw [← sml]
def Tn : ℕ->ℕ
 | 0 => 1
 | K+1 => Tn K+(K+2)
theorem Tn_formula (K : ℕ) : 2*Tn K=(K+1)*(K+2) := by
 induction K with
 | zero => rfl
 | succ K ih => simp only [Tn]; grind
def tri : ℕ->ℕ->ℕ × ℕ
 | 0,_ => (0,0)
 | K+1,t => if t<Tn K then tri K t else (t-Tn K,K+1-(t-Tn K))
theorem tri_mem : ∀ K t,t<Tn K->(tri K t).1+(tri K t).2≤K := by
 intro K
 induction K with
 | zero => intro t _; simp [tri]
 | succ K ih =>
  intro t ht
  simp only [tri]
  by_cases h : t<Tn K
  .
   rw [if_pos h]; have := ih t h; omega
  .
   rw [if_neg h]; simp only [Tn] at ht; simp only; omega
theorem tri_surj : ∀ K a b,a+b≤K->∃ t,t<Tn K∧tri K t=(a,b) := by
 intro K
 induction K with
 | zero =>
  intro a b h; refine ⟨0,by simp [Tn],?_⟩
  have ha : a=0 := by omega
  have hb : b=0 := by omega
  subst ha; subst hb; rfl
 | succ K ih =>
  intro a b h
  by_cases hab : a+b≤K
  .
   obtain ⟨t,ht,he⟩ := ih a b hab
   refine ⟨t,by simp only [Tn]; omega,?_⟩
   simp only [tri]; rw [if_pos ht,he]
  .
   refine ⟨Tn K+a,by simp only [Tn]; omega,?_⟩
   simp only [tri]; rw [if_neg (by omega)]
   rw [show Tn K+a-Tn K=a by omega,show K+1-a=b by omega]
theorem tri_inj : ∀ K t1 t2,t1<Tn K->t2<Tn K->tri K t1=tri K t2->t1=t2 := by
 intro K
 induction K with
 | zero => intro t1 t2 h1 h2 _; simp only [Tn] at h1 h2; omega
 | succ K ih =>
  intro t1 t2 h1 h2 he
  simp only [tri] at he
  simp only [Tn] at h1 h2
  by_cases c1 : t1<Tn K
  .
   by_cases c2 : t2<Tn K
   .
    rw [if_pos c1,if_pos c2] at he; exact ih t1 t2 c1 c2 he
   .
    rw [if_pos c1,if_neg c2] at he
    have m := tri_mem K t1 c1
    rw [he] at m; simp only at m; omega
  .
   by_cases c2 : t2<Tn K
   .
    rw [if_neg c1,if_pos c2] at he
    have m := tri_mem K t2 c2
    rw [← he] at m; simp only at m; omega
   .
    rw [if_neg c1,if_neg c2] at he
    have := congrArg Prod.fst he; simp only at this; omega
def E1 (pr : ℕ × ℕ) (i j : ℕ) : ℚ := if i=pr.1∧j=pr.2 then 1 else 0
theorem part2b (F : ℕ->ℚ) (e : ℕ) (he : 1≤e) (P : ℕ->ℕ->ℚ)
  (hP : ∃ i j,i+j≤e∧P i j≠0) (hann : ∀ n,act e P F n=0) (k : ℕ) (hk : e≤k)
  (Ps : ℕ->ℕ->ℕ->ℚ) :
  ∃ c : ℕ->ℚ,(∃ idx,idx<(((k+1)*(k+2)) / 2-((k-e+1)*(k-e+2)) / 2)+1∧c idx≠0) ∧
   ∀ n : ℕ,sm ((((k+1)*(k+2)) / 2-((k-e+1)*(k-e+2)) / 2)+1)
    (fun idx => c idx*act k (Ps idx) F n)=0 := by
 have f1 := Tn_formula k
 have f2 := Tn_formula (k-e)
 have hB : ((k+1)*(k+2)) / 2-((k-e+1)*(k-e+2)) / 2=Tn k-Tn (k-e) := by
  rw [show k-e+2=k-e+1+1 by omega] at f2 ⊢
  omega
 have hle : Tn (k-e)≤Tn k := by
  have : (k-e+1)*(k-e+2)≤(k+1)*(k+2) := Nat.mul_le_mul (by omega) (by omega)
  omega
 rw [hB]
 generalize hBd : Tn k-Tn (k-e)=B
 generalize hTe : Tn (k-e)=Te at hle
 have hN : B+1+Te=Tn k+1 := by omega
 let V : ℕ->ℕ × ℕ->ℚ := fun idx xy => if idx<B+1 then
   (if xy.1+xy.2≤k then Ps idx xy.1 xy.2 else 0)
  else mul (k-e) e (E1 (tri (k-e) (idx-(B+1)))) P xy.1 xy.2
 obtain ⟨c,⟨idx1,hidx1,hc1⟩,hsum⟩ := elim (tri k) (Tn k) (B+1+Te) V (by omega) (by
  intro idx xy hidx hxy
  by_cases hd : xy.1+xy.2≤k
  .
   obtain ⟨t,ht,htr⟩ := tri_surj k xy.1 xy.2 hd
   exact absurd htr (hxy t ht)
  .
   simp only [V]
   by_cases hi : idx<B+1
   .
    rw [if_pos hi,if_neg hd]
   .
    rw [if_neg hi]; exact part1b (k-e) e _ _ _ _ (by omega))
 have hsplit : ∀ xy,sm (B+1) (fun idx => c idx*V idx xy) +
   sm Te (fun t => c (B+1+t)*mul (k-e) e (E1 (tri (k-e) t)) P xy.1 xy.2)=0 := by
  intro xy
  have h := hsum xy
  rw [sm_split] at h
  rw [← h]; congr 1
  apply smc; intro t _
  simp only [V]; rw [if_neg (by omega),show B+1+t-(B+1)=t by omega]
 have hnz : ∃ idx,idx<B+1∧c idx≠0 := by
  apply bc; intro hno
  have hz : ∀ idx,idx<B+1->c idx=0 := fun idx hi =>
   bc (fun hne => hno ⟨idx,hi,hne⟩)
  have hge : B+1≤idx1 := bc (fun h => hc1 (hz idx1 (by omega)))
  let t0 := idx1-(B+1)
  let Qop : ℕ->ℕ->ℚ := fun i j => sm Te (fun t => c (B+1+t)*E1 (tri (k-e) t) i j)
  have hzero : ∀ x y,mul (k-e) e Qop P x y=0 := by
   intro x y
   have h := hsplit (x,y)
   rw [smz (fun idx hi => by rw [hz idx hi]; grind)] at h
   simp only [Qop]; rw [mul_lin_left]; grind
  have ht0 : t0<Tn (k-e) := by omega
  obtain ⟨u,v,_,huv⟩ := part1d (k-e) e Qop P
   ⟨(tri (k-e) t0).1,(tri (k-e) t0).2,tri_mem _ _ ht0,by
    simp only [Qop]
    rw [sm1 (t0 := t0) (by omega)]
    .
     simp only [E1,and_self,if_true]
     rw [show B+1+t0=idx1 by omega]; grind
    .
     intro t ht hne
     have : E1 (tri (k-e) t) (tri (k-e) t0).1 (tri (k-e) t0).2=0 := by
      simp only [E1]; rw [if_neg]
      intro ⟨h1,h2⟩
      exact hne (tri_inj _ _ _ (by omega) ht0 (Prod.ext h1.symm h2.symm))
     rw [this]; grind⟩ hP
  exact huv (hzero u v)
 refine ⟨c,hnz,fun n => ?_⟩
 have h0 : act k (fun x y => sm (B+1+Te) (fun idx => c idx*V idx (x,y))) F n=0 :=
  act_zero_op _ _ _ _ (fun x y => hsum (x,y))
 rw [act_lin,sm_split] at h0
 rw [← h0]
 have hsecond : sm Te (fun t => c (B+1+t)*act k (fun x y => V (B+1+t) (x,y)) F n)=0 := by
  apply smz; intro t _
  have e1 : act k (fun x y => V (B+1+t) (x,y)) F n =
    act k (mul (k-e) e (E1 (tri (k-e) t)) P) F n := by
   apply act_congr; intro x y; simp only [V]; rw [if_neg (by omega),show B+1+t-(B+1)=t by omega]
  have e2 := part1c (k-e) e (E1 (tri (k-e) t)) P F n
  rw [show k-e+e=k by omega] at e2
  have e3 : act e P F=fun _ => 0 := by funext m; exact hann m
  rw [e1,e2,e3,act_zero_fun]; grind
 rw [hsecond]
 have : sm (B+1) (fun idx => c idx*act k (fun x y => V idx (x,y)) F n) =
   sm (B+1) (fun idx => c idx*act k (Ps idx) F n) := by
  apply smc; intro idx hidx
  have : act k (fun x y => V idx (x,y)) F n=act k (fun x y => if x+y≤k then Ps idx x y else 0) F n := by
   apply act_congr; intro x y; simp only [V]; rw [if_pos hidx]
  rw [this,act_trunc]
 rw [this]; grind
end W
namespace W
theorem part3a (F : ℕ->ℚ) (c c0 : ℕ)
  (hdim : ∀ k : ℕ,∀ Ps : ℕ->ℕ->ℕ->ℚ,∃ c' : ℕ->ℚ,(∃ idx,idx<c*k+c0+1∧c' idx≠0) ∧
    ∀ n : ℕ,sm (c*k+c0+1) (fun idx => c' idx*act k (Ps idx) F n)=0)
  (r d : ℕ) (h : c*(r+d)+c0<(r+1)*(d+1)) :
  ∃ P : ℕ->ℕ->ℚ,(∀ i j,d<i->P i j=0)∧(∀ i j,r<j->P i j=0) ∧
   (∃ i j,i≤d∧j≤r∧P i j≠0)∧(∀ n,act (r+d) P F n=0) := by
 let box : ℕ->ℕ × ℕ := fun idx => (idx / (r+1),idx % (r+1))
 obtain ⟨c',⟨idx0,hidx0,hc0⟩,hsum⟩ := hdim (r+d) (fun idx => E1 (box idx))
 have hdiv : ∀ idx,idx<c*(r+d)+c0+1->idx / (r+1)≤d := by
  intro idx hidx
  have : idx / (r+1)<d+1 := (Nat.div_lt_iff_lt_mul (show 0<r+1 by omega)).mpr (by
   rw [Nat.mul_comm]; omega)
  omega
 have hmod : ∀ idx,idx % (r+1)≤r := fun idx => by
  have := Nat.mod_lt idx (show 0<r+1 by omega); omega
 have hinj : ∀ idx,idx / (r+1)=idx0 / (r+1)->idx % (r+1)=idx0 % (r+1)->idx=idx0 := by
  intro idx h1 h2
  calc idx=(r+1)*(idx / (r+1))+idx % (r+1) := (Nat.div_add_mod idx (r+1)).symm
   _=(r+1)*(idx0 / (r+1))+idx0 % (r+1) := by rw [h1,h2]
   _=idx0 := Nat.div_add_mod idx0 (r+1)
 refine ⟨fun i j => sm (c*(r+d)+c0+1) (fun idx => c' idx*E1 (box idx) i j),?_,?_,?_,?_⟩
 .
  intro i j hi
  apply smz; intro idx hidx
  simp only [E1,box]; rw [if_neg (by have := hdiv idx hidx; omega)]; grind
 .
  intro i j hj
  apply smz; intro idx _
  simp only [E1,box]; rw [if_neg (by have := hmod idx; omega)]; grind
 .
  refine ⟨idx0 / (r+1),idx0 % (r+1),hdiv idx0 hidx0,hmod idx0,?_⟩
  show sm _ (fun idx => c' idx*E1 (box idx) (idx0 / (r+1)) (idx0 % (r+1)))≠0
  rw [sm1 (t0 := idx0) hidx0]
  .
   simp only [E1,box,and_self,if_true]; grind
  .
   intro idx _ hne
   simp only [E1,box]
   rw [if_neg (fun ⟨h1,h2⟩ => hne (hinj idx h1.symm h2.symm))]; grind
 .
  intro n
  rw [act_lin]; exact hsum n
theorem part2c (F : ℕ->ℚ)
  (hd : ∃ c c0 : ℕ,∀ k : ℕ,∀ Ps : ℕ->ℕ->ℕ->ℚ,∃ c' : ℕ->ℚ,
    (∃ idx,idx<c*k+c0+1∧c' idx≠0) ∧
    ∀ n : ℕ,sm (c*k+c0+1) (fun idx => c' idx*act k (Ps idx) F n)=0) :
  ∃ e : ℕ,1≤e∧∃ P : ℕ->ℕ->ℚ,
   (∀ i j,e<i+j->P i j=0)∧(∃ i j,i+j≤e∧P i j≠0)∧∀ n,act e P F n=0 := by
 obtain ⟨c,c0,hdim⟩ := hd
 let m := 2*c+c0+1
 have hm : c*(m+m)+c0<(m+1)*(m+1) := by
  have : 2*c*m≤m*m := Nat.mul_le_mul_right m (by omega)
  grind
 obtain ⟨P,h1,h2,⟨i0,j0,hi0,hj0,hP0⟩,h4⟩ := part3a F c c0 hdim m m hm
 refine ⟨m+m,by omega,P,fun i j hij => ?_,⟨i0,j0,by omega,hP0⟩,h4⟩
 by_cases hi : m<i
 .
  exact h1 i j hi
 .
  exact h2 i j (by omega)
theorem ineq3b (c c0 r : ℕ) (hr : c≤r) :
  c*(r+(c*r+c0) / (r+1-c))+c0<(r+1)*((c*r+c0) / (r+1-c)+1) := by
 obtain ⟨t,rfl⟩ : ∃ t,r=c+t := ⟨r-c,by omega⟩
 rw [show c+t+1-c=t+1 by omega]
 have hlt := Nat.lt_mul_div_succ (c*(c+t)+c0) (Nat.succ_pos t)
 generalize (c*(c+t)+c0) / (t+1)=d at hlt ⊢
 grind
theorem ineq3c (c c0 d : ℕ) (hd : c≤d) :
  c*((c*d+c0) / (d+1-c)+d)+c0<((c*d+c0) / (d+1-c)+1)*(d+1) := by
 obtain ⟨t,rfl⟩ : ∃ t,d=c+t := ⟨d-c,by omega⟩
 rw [show c+t+1-c=t+1 by omega]
 have hlt := Nat.lt_mul_div_succ (c*(c+t)+c0) (Nat.succ_pos t)
 generalize (c*(c+t)+c0) / (t+1)=r at hlt ⊢
 grind
theorem fact_pos (n : ℕ) : 0<Nat.factorial n := by
 induction n with
 | zero => exact Nat.zero_lt_one
 | succ n ih => rw [fact_succ]; exact Nat.mul_pos (Nat.succ_pos n) ih
theorem fact_ne (n : ℕ) : ((Nat.factorial n : ℕ) : ℚ)≠0 := by
 have := fact_pos n
 intro h
 have h2 : Nat.factorial n=0 := by exact_mod_cast h
 omega
def ex (n : ℕ) : ℚ := 1 / ((Nat.factorial n : ℕ) : ℚ)
theorem rf_exp : ∀ y m,rf m y*ex (m+y)=ex m := by
 intro y
 induction y with
 | zero => intro m; simp only [rf,Nat.add_zero]; grind
 | succ y ih =>
  intro m
  simp only [rf]
  rw [show m+(y+1)=m+1+y by omega,Rat.mul_assoc,ih (m+1)]
  simp only [ex]
  have h1 := fact_ne m
  rw [fact_succ,Rat.natCast_mul]
  have h2 : ((m+1 : ℕ) : ℚ)≠0 := by
   intro h; have : m+1=0 := by exact_mod_cast h
   omega
  grind
theorem D_ex (y : ℕ) : it y Ds ex=ex := by
 funext m; rw [it_D,rf_exp]
theorem act_ex (k : ℕ) (R : ℕ->ℕ->ℚ) (n : ℕ) :
  act k R ex n=sm (k+1) (fun x => (if x<k+1 then sm (k+1-x) (fun y => R x y) else 0)*it x Xs ex n) := by
 unfold act
 apply smc; intro x hx
 rw [if_pos hx,← smr]
 apply smc; intro y _
 rw [D_ex]
theorem part4dim (k : ℕ) (Ps : ℕ->ℕ->ℕ->ℚ) :
  ∃ c : ℕ->ℚ,(∃ idx,idx<k+1+1∧c idx≠0) ∧
   ∀ n : ℕ,sm (k+1+1) (fun idx => c idx*act k (Ps idx) ex n)=0 := by
 obtain ⟨c,hc,hsum⟩ := elim (fun t => t) (k+1) (k+1+1)
  (fun idx x => if x<k+1 then sm (k+1-x) (fun y => Ps idx x y) else 0) (by omega) (by
   intro idx x _ hx
   rw [if_neg]; intro hlt; exact hx x hlt rfl)
 refine ⟨c,hc,fun n => ?_⟩
 have e1 : sm (k+1+1) (fun idx => c idx*act k (Ps idx) ex n) =
   sm (k+1+1) (fun idx => sm (k+1) (fun x =>
    c idx*((if x<k+1 then sm (k+1-x) (fun y => Ps idx x y) else 0)*it x Xs ex n))) := by
  apply smc; intro idx _; rw [act_ex,← sml]
 rw [e1,sm_comm]
 apply smz; intro x _
 have e2 : sm (k+1+1) (fun idx => c idx*((if x<k+1 then sm (k+1-x) (fun y => Ps idx x y) else 0)*it x Xs ex n))
  =sm (k+1+1) (fun idx => c idx*(if x<k+1 then sm (k+1-x) (fun y => Ps idx x y) else 0))*it x Xs ex n := by
  rw [← smr]; apply smc; intro idx _; grind
 rw [e2,hsum x]; grind
end W
namespace W
def pq (n : ℕ) (f : ℕ->ℚ) : ℚ := Nat.rec 1 (fun k acc => acc*f k) n
theorem sm_one (f : ℕ->ℚ) : sm 1 f=f 0 := by
 show 0+f 0=f 0; grind
theorem sm_two (f : ℕ->ℚ) : sm 2 f=f 0+f 1 := by
 show (0+f 0)+f 1=f 0+f 1; grind
theorem sm_three (f : ℕ->ℚ) : sm 3 f=f 0+f 1+f 2 := by
 show ((0+f 0)+f 1)+f 2=f 0+f 1+f 2; grind
theorem act_one (R : ℕ->ℕ->ℚ) (F : ℕ->ℚ) (n : ℕ) :
  act 1 R F n=R 0 0*F n+R 0 1*Ds F n+R 1 0*Xs F n := by
 show sm 2 (fun i => sm (2-i) (fun j => R i j*(it i Xs (it j Ds F)) n))=_
 rw [sm_two,show 2-0=2 from rfl,show 2-1=1 from rfl,sm_two,sm_one]
 show R 0 0*F n+R 0 1*Ds F n+R 1 0*Xs F n=_
 rfl
theorem act_two (R : ℕ->ℕ->ℚ) (F : ℕ->ℚ) (n : ℕ) :
  act 2 R F n=R 0 0*F n+R 1 1*it 1 Xs (it 1 Ds F) n +
   (R 0 1*it 0 Xs (it 1 Ds F) n+R 0 2*it 0 Xs (it 2 Ds F) n +
    R 1 0*it 1 Xs (it 0 Ds F) n+R 2 0*it 2 Xs (it 0 Ds F) n) := by
 show sm 3 (fun i => sm (3-i) (fun j => R i j*(it i Xs (it j Ds F)) n))=_
 rw [sm_three,show 3-0=3 from rfl,show 3-1=2 from rfl,show 3-2=1 from rfl,
  sm_three,sm_two,sm_one]
 show R 0 0*F n+_+_+(_+_)+_=_
 grind
theorem part4exp_ann (n : ℕ) :
  act 1 (fun i j => if i=0∧j=1 then 1 else if i=0∧j=0 then -1 else 0) ex n=0 := by
 rw [act_one]
 simp only [Ds,ex]
 rw [if_neg (by decide),if_pos (by decide),if_pos (by decide),if_neg (by decide),if_neg (by decide)]
 have h1 := fact_ne n
 rw [fact_succ,Rat.natCast_mul]
 have h2 : ((n+1 : ℕ) : ℚ)≠0 := by
  intro h; have : n+1=0 := by exact_mod_cast h
  omega
 grind
def sg (k : ℕ) : ℚ := if (k+1) % 2=0 then (1 : ℚ) else (-1 : ℚ)
theorem sg_succ (k : ℕ) : sg (k+1) =-sg k := by
 simp only [sg]
 by_cases h : (k+1) % 2=0
 .
  rw [if_pos h,if_neg (by omega)]
 .
  rw [if_neg h,if_pos (by omega)]; grind
theorem alt (n : ℕ) : sm (n+2) (fun k => sg k*((Nat.choose (n+1) k : ℕ) : ℚ))=0 := by
 rw [sss]
 have e1 : sm (n+1) (fun t => sg (t+1)*((Nat.choose (n+1) (t+1) : ℕ) : ℚ)) =
   sm (n+1) (fun t =>-(sg t*((Nat.choose n t : ℕ) : ℚ))) +
   sm (n+1) (fun t => sg (t+1)*((Nat.choose n (t+1) : ℕ) : ℚ)) := by
  rw [← sm_add]; apply smc; intro t _
  rw [choose_succ_succ,Rat.natCast_add,sg_succ]; grind
 have e2 : sm (n+1) (fun t => sg (t+1)*((Nat.choose n (t+1) : ℕ) : ℚ)) =
   sm (n+1) (fun t => sg t*((Nat.choose n t : ℕ) : ℚ))-sg 0*((Nat.choose n 0 : ℕ) : ℚ) := by
  have := sss (n+1) (fun t => sg t*((Nat.choose n t : ℕ) : ℚ))
  rw [sm_succ (n+1),choose_lt n (n+1) (by omega)] at this
  grind
 have e3 : sm (n+1) (fun t =>-(sg t*((Nat.choose n t : ℕ) : ℚ))) =
  -sm (n+1) (fun t => sg t*((Nat.choose n t : ℕ) : ℚ)) := by
  have := sml (n+1) (-1) (fun t => sg t*((Nat.choose n t : ℕ) : ℚ))
  rw [show -sm (n+1) (fun t => sg t*((Nat.choose n t : ℕ) : ℚ)) =
   -1*sm (n+1) (fun t => sg t*((Nat.choose n t : ℕ) : ℚ)) by grind,← this]
  apply smc; intro t _; grind
 rw [e1,e2,e3,choose_zero_right,choose_zero_right]; grind
theorem part4b : ∀ cG h : ℚ,cG≠0 ->
    let G : ℚ->ℚ := fun _ => cG
    let f_coeff : ℕ->ℚ := fun d =>
     sm d (fun k0 =>
      (if (k0+1) % 2=0 then (1 : ℚ) else (-1 : ℚ)) *
       ((Nat.choose (d-1) k0 : ℕ) : ℚ) *
       pq d (fun i0 => G ((((i0+1 : ℕ) : ℚ)-((k0+1 : ℕ) : ℚ))*h)))
    let F_egf : ℕ->ℚ := fun d =>
     match d with
     | 0 => 0
     | d+1 => f_coeff (d+1) / ((Nat.factorial (d+1) : ℕ) : ℚ)
    let P_egf : ℕ->ℕ->ℚ := fun i j =>
     if i=1∧j=1 then 1 else if i=0∧j=0 then -1 else 0
    f_coeff 1=-cG ∧
    (∀ d : ℕ,2≤d->f_coeff d=0) ∧
    (∃ n,F_egf n≠0) ∧
    (∀ n,act 2 P_egf F_egf n=0) := by
 intro cG h hcG G f_coeff F_egf P_egf
 have hf : ∀ d,f_coeff d=sm d (fun k0 => sg k0*((Nat.choose (d-1) k0 : ℕ) : ℚ))*pq d (fun _ => cG) := by
  intro d
  show sm d (fun k0 => sg k0*((Nat.choose (d-1) k0 : ℕ) : ℚ)*pq d (fun _ => cG))=_
  rw [smr]
 have h1 : f_coeff 1=-cG := by
  rw [hf,sm_one,show 1-1=0 from rfl,choose_zero_right]
  show sg 0*((1 : ℕ) : ℚ)*(1*cG)=-cG
  simp only [sg]; rw [if_neg (by decide)]; grind
 have h2 : ∀ d : ℕ,2≤d->f_coeff d=0 := by
  intro d hd
  obtain ⟨m,rfl⟩ : ∃ m,d=m+2 := ⟨d-2,by omega⟩
  rw [hf,show m+2-1=m+1 by omega,alt]; grind
 refine ⟨h1,h2,⟨1,?_⟩,fun n => ?_⟩
 .
  show f_coeff 1 / ((Nat.factorial 1 : ℕ) : ℚ)≠0
  rw [h1,show Nat.factorial 1=1 from rfl]; grind
 .
  rw [act_two]
  simp only [P_egf]
  rw [if_neg (by decide),if_pos (by decide),if_pos (by decide),if_neg (by decide),if_neg (by decide),
   if_neg (by decide),if_neg (by decide),if_neg (by decide),if_neg (by decide),if_neg (by decide),
   if_neg (by decide)]
  rw [it_X,it_D]
  match n with
  | 0 =>
   show -1*F_egf 0+1*0+_=0
   show -1*0+1*0+(0*it 0 Xs (it 1 Ds F_egf) 0+0*it 0 Xs (it 2 Ds F_egf) 0 +
    0*it 1 Xs (it 0 Ds F_egf) 0+0*it 2 Xs (it 0 Ds F_egf) 0)=0
   grind
  | 1 =>
   rw [if_pos (by decide)]
   show -1*F_egf 1+1*(rf 0 1*F_egf 1)+_=0
   simp only [rf]; grind
  | m+2 =>
   have hz : F_egf (m+2)=0 := by
    show f_coeff (m+1+1) / _=0
    rw [h2 (m+1+1) (by omega)]; grind
   rw [if_pos (by omega),show m+2-1+1=m+2 by omega,hz]; grind
end W
theorem OMA.solution : type_of% @OMA.S_mo_285581.main := by
 intro sumQ prodQ iter X D weylAct inBernstein isNonzeroOp weylMul linDep dimLe
 refine ⟨⟨fun F n => W.part1a F n,fun a b P Q => W.part1b a b P Q,
   fun a b P Q F n => W.part1c a b P Q F n,
   fun a b P Q hP hQ => W.part1d a b P Q hP hQ⟩,
  ⟨fun F hF k => W.part2a F hF k,
   fun F e he P hP hann k hk Ps => W.part2b F e he P hP hann k hk Ps,
   fun F hd => W.part2c F hd⟩,
  ⟨fun F c c0 hdim r d h => W.part3a F c c0 hdim r d h,
   fun F c c0 hdim r hr => W.part3a F c c0 hdim r _ (W.ineq3b c c0 r hr),
   fun F c c0 hdim d hd => W.part3a F c c0 hdim _ d (W.ineq3c c c0 d hd)⟩,
  ⟨⟨⟨0,?_⟩,fun n => W.part4exp_ann n,
   fun k => ⟨W.part2a W.ex ⟨0,?_⟩ k,fun Ps => W.part4dim k Ps⟩⟩,
   W.part4b⟩⟩
 .
  show (1 : ℚ) / ((Nat.factorial 0 : ℕ) : ℚ)≠0
  rw [W.fact_zero]; grind
 .
  show (1 : ℚ) / ((Nat.factorial 0 : ℕ) : ℚ)≠0
  rw [W.fact_zero]; grind
