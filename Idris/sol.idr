module eq

I: Type
O: Type 
ND : O -> Type 

APF : Nat -> Type 
APF Z = O
APF (S n) = I -> APF n

AFF : Nat -> Type 
AFF Z = I 
AFF (S n) = I -> AFF n

eq : I -> I -> O
And : O -> O -> O
Or : O -> O -> O 
Imp : O -> O -> O
Equiv : O -> O -> O
Bot : O 
Neg : O -> O
All : (I -> O) -> O
All2 : (n:Nat) -> ((APF n)->O)->O


And_I : (a:O) -> (b:O) -> ND a -> ND b -> ND (And a b)
And_EL : (a:O) -> (b:O) -> ND (And a b) -> ND b
And_ER : (a:O) -> (b:O) -> ND (And a b) -> ND a 

Or_IL : (a:O) -> (b:O) -> ND b -> ND (Or a b)
Or_IR : (a:O) -> (b:O) -> ND a -> ND (Or a b)
Or_E : (a:O) -> (b:O) -> (c:O) -> ND (Or a b) -> (ND a -> ND c) -> (ND b -> ND c) -> ND c

Imp_I : (a:O) -> (b:O) -> (ND a -> ND b) -> ND (Imp a b)
Imp_E : (a:O) -> (b:O) -> ND (Imp a b) -> ND a -> ND b 

Neg_I : (a:O) -> (ND a -> ND Bot) -> ND (Neg a)
Neg_E : (a:O) -> ND a -> ND (Neg a) -> ND Bot 
RAA : (a:O) -> ND (Neg (Neg a)) -> ND a 



Equiv_I : (a:O) -> (b:O) -> (ND a -> ND b) -> (ND b -> ND a) -> ND (Equiv a b)
Equiv_EL : (a:O) -> (b:O) -> ND (Equiv a b) -> ND a -> ND b
Equiv_ER : (a:O) -> (b:O) -> ND (Equiv a b) -> ND b -> ND a



All_I : (f:I->O) -> ((x:I) -> ND (f x)) -> ND (All (\x:I => f x))
All_E : (f:I->O) -> (x:I) -> ND (All (\x:I => f x)) -> ND (f x)


eq_I : (x:I) -> ND (eq x x)
eq_E : (t:I) -> (s:I) -> (a:I->O) -> ND (eq t s) -> ND (a t) -> ND (a s)



All2_I : (n:Nat) -> (f:APF n -> O) -> ((X:APF n) -> ND (f X)) -> ND (All2 n (\X:APF n => f X))
All2_E : (n:Nat) -> (f:APF n -> O) -> (X:APF n) -> ND (All2 n (\X:APF n => f X)) -> ND (f X)



eqLBNZ : I -> I -> O 
eqLBNZ x y = All2 1 (\X:I->O => Equiv (X x) (X y))




----------------------------------------------------------------------------------------------------

-- trans equivalencia 

Equiv_trans : (a:O) -> (b:O) -> (c:O) -> ND (Equiv a b) -> ND (Equiv b c) -> ND (Equiv a c)
Equiv_trans a b c p_ab p_bc =
    Equiv_I a c 
        (\p_a => Equiv_EL b c p_bc (Equiv_EL a b p_ab p_a))
        (\p_b => Equiv_ER a b p_ab (Equiv_ER b c p_bc p_b))

----------------------------------------------------------------------------------------------------






-- eq => lbnz 

proof1 : (x:I) -> (y:I) -> ND (eq x y) -> ND (eqLBNZ x y)
proof1 x y p = All2_I 1 (\X:I->O => Equiv (X x) (X y)) 
                (\X:I->O => eq_E x y (\z:I => Equiv (X x) (X z)) p 
                    (Equiv_I (X x) (X x) (\p1=>p1) (\p2=>p2))
                )



-- lbnz => eq

proof2 : (x:I) -> (y:I) -> ND (eqLBNZ x y) -> ND (eq x y)
proof2 x y p =
    Equiv_EL (eq x x) (eq x y) 
        (All2_E 1 (\X:I->O => Equiv (X x) (X y)) (\z:I => eq x z) p) 
        (eq_I x)





-------------------------------------------- eq lnbz deriva E=lbnz e I=lbnz



lbnz_I : (x:I) -> ND (eqLBNZ x x)
lbnz_I x = All2_I 1 (\X:I->O => Equiv (X x) (X x)) (\X:I->O => Equiv_I (X x) (X x) (\pf=> pf) (\pf=> pf))


lbnz_E : (t:I) -> (s:I) -> (a:I->O) -> ND (eqLBNZ t s) -> ND (a t) -> ND (a s)
lbnz_E t s a p_ts p_at = Equiv_EL (a t) (a s) (All2_E 1 (\X:I->O => Equiv (X t) (X s)) a p_ts) p_at



 ---------------------------------------------------------------------------------------------------   
-- eq satisfaz axiomas de van dalen 

eq_refl : (x:I) -> ND (eq x x)
eq_refl x = eq_I x


eq_sym : (x:I) -> (y:I) -> ND (eq x y) -> ND (eq y x)
eq_sym x y p = eq_E x y (\z:I => eq z x) p (eq_I x) 

eq_trans : (x:I) -> (y:I) -> (z:I) -> ND (eq x y) -> ND (eq y z) -> ND (eq x z)
eq_trans x y z p_xy p_yz = eq_E y z (\w:I=> eq x w) p_yz p_xy




data Vec_eq : Nat -> Type where
  Nil'  : Vec_eq Z
  Cons' : Vec_eq n -> (x:I) -> (y:I) -> ND (eq x y) -> Vec_eq (S n)








VecFncLeft : (n:Nat) -> Vec_eq n -> AFF n -> I
VecFncLeft Z v f =
    case v of Nil' => f
VecFncLeft (S k) v f = 
    case v of Cons' v' x y pxy => VecFncLeft k v' (f x) 


VecFncRight : (n:Nat) -> Vec_eq n -> AFF n -> I
VecFncRight Z v f = 
    case v of Nil' => f 
VecFncRight (S k) v f =
    case v of Cons' v' x y pxy => VecFncRight k v' (f y)


eq_4 : (n:Nat) -> (v:Vec_eq n) -> (f:AFF n) -> ND (eq (VecFncLeft n v f) (VecFncRight n v f))  -- arity individual function : AIF
eq_4 Z v f =
    case v of Nil' => eq_I f
eq_4 (S k) v f = 
  case v of
    Cons' v' x y pxy =>
        let step1 =
            eq_E x y
              (\z:I => eq (VecFncLeft k v' (f x))
                           (VecFncLeft k v' (f z)))
              pxy
              (eq_I (VecFncLeft k v' (f x)))

            step2 = eq_4 k v' (f y)

      in
        eq_trans
          (VecFncLeft k v' (f x))
          (VecFncLeft k v' (f y))
          (VecFncRight k v' (f y))
          step1
          step2


VecPredLeft : (n:Nat) -> Vec_eq n -> APF n -> O
VecPredLeft Z v p =
    case v of Nil' => p
VecPredLeft (S k) v p = 
    case v of Cons' v' x y pxy => VecPredLeft k v' (p x) 

VecPredRight : (n:Nat) -> Vec_eq n -> APF n -> O 
VecPredRight Z v p = 
    case v of Nil' => p 
VecPredRight (S k) v p =
    case v of Cons' v' x y pxy => VecPredRight k v' (p y)


eq_5 : (n:Nat) -> (v:Vec_eq n) -> (p:APF n) -> ND (Equiv (VecPredLeft n v p) (VecPredRight n v p))

eq_5 Z v p =
    case v of Nil' => Equiv_I p p (\prf => prf) (\prf => prf)

eq_5 (S k) v p = 
    case v of
     Cons' v' x y pxy =>
        let step1 = Equiv_I (VecPredLeft k v' (p x)) (VecPredLeft k v' (p y))
                            (\pf => eq_E x y (\z:I => VecPredLeft k v' (p z)) pxy pf)
                            (\pf => eq_E y x (\z:I => VecPredLeft k v' (p z)) (eq_sym x y pxy) pf) 
            step2 = eq_5 k v' (p y)
        in
        Equiv_trans (VecPredLeft k v' (p x)) (VecPredLeft k v' (p y)) (VecPredRight k v' (p y)) step1 step2









-------------------------------------------------------------





-- eq leibniz satisfaz axiomas de van dalen 

lbnz_refl : (x:I) -> ND (eqLBNZ x x)
lbnz_refl x = All2_I 1 (\X:I->O => Equiv (X x) (X x)) 
                (\X:I->O => Equiv_I (X x) (X x) (\p1 => p1) (\p2 => p2))


lbnz_sym : (x:I) -> (y:I) -> ND (eqLBNZ x y) -> ND (eqLBNZ y x)
lbnz_sym x y p =
    All2_I 1 (\X:I->O => Equiv (X y) (X x)) 
        (\X:I->O => Equiv_I (X y) (X x) 
        
            (\p_Xy => Equiv_ER (X x) (X y) (All2_E 1 (\X:I->O => Equiv (X x) (X y)) X p) (p_Xy))
            (\p_Xx => Equiv_EL (X x) (X y) (All2_E 1 (\X:I->O => Equiv (X x) (X y)) X p) (p_Xx))
        )

lbnz_trans : (x:I) -> (y:I) -> (z:I) -> ND (eqLBNZ x y) -> ND (eqLBNZ y z) -> ND (eqLBNZ x z)
lbnz_trans x y z p_xy p_yz = All2_I 1 (\X:I->O => Equiv (X x) (X z))
        (\X:I->O => Equiv_trans (X x) (X y) (X z) 
            (All2_E 1 (\X:I->O => Equiv (X x) (X y)) X p_xy)
            (All2_E 1 (\X:I->O => Equiv (X y) (X z)) X p_yz)
        )






data Vec_eqLBNZ : Nat -> Type where
  Nil''  : Vec_eqLBNZ Z
  Cons'' : Vec_eqLBNZ n -> (x:I) -> (y:I) -> ND (eqLBNZ x y) -> Vec_eqLBNZ (S n)





LBNZVecFncLeft : (n:Nat) -> Vec_eqLBNZ n -> AFF n -> I
LBNZVecFncLeft Z v f =
    case v of Nil'' => f
LBNZVecFncLeft (S k) v f = 
    case v of Cons'' v' x y pxy => LBNZVecFncLeft k v' (f x) 


LBNZVecFncRight : (n:Nat) -> Vec_eqLBNZ n -> AFF n -> I
LBNZVecFncRight Z v f = 
    case v of Nil'' => f 
LBNZVecFncRight (S k) v f =
    case v of Cons'' v' x y pxy => LBNZVecFncRight k v' (f y)





VecLBNZ_eq : (n:Nat) -> (Vec_eqLBNZ n) -> (Vec_eq n)
VecLBNZ_eq Z v =
    case v of Nil'' => Nil' 

VecLBNZ_eq (S k) v =
    case v of Cons'' v' x y pxy => Cons' (VecLBNZ_eq k v') x y (proof2 x y pxy) 


Veceq_LBNZ : (n:Nat) -> (Vec_eq n) -> (Vec_eqLBNZ n) 
Veceq_LBNZ Z v =   
    case v of Nil' => Nil'' 

Veceq_LBNZ (S k) v =
    case v of Cons' v' x y pxy => Cons'' (Veceq_LBNZ k v') x y (proof1 x y pxy)


lbnz_4 : (n:Nat) -> (v:Vec_eqLBNZ n) -> (f:AFF n) -> ND (eqLBNZ (LBNZVecFncLeft n v f) (LBNZVecFncRight n v f))
lbnz_4 Z v f =
    case v of Nil'' => lbnz_I f
lbnz_4 (S k) v f = 
    case v of
     Cons'' v' x y pxy => 
        let step1 =
            lbnz_E x y (\z:I => eqLBNZ (LBNZVecFncLeft k v' (f x)) (LBNZVecFncLeft k v' (f z))) pxy (lbnz_I (LBNZVecFncLeft k v' (f x)))
            step2 = lbnz_4 k v' (f y)

        in
            lbnz_trans (LBNZVecFncLeft k v' (f x)) (LBNZVecFncLeft k v' (f y)) (LBNZVecFncRight k v' (f y)) step1 step2
         




LBNZVecPredLeft : (n:Nat) -> Vec_eqLBNZ n -> APF n -> O
LBNZVecPredLeft Z v p =
    case v of Nil'' => p
LBNZVecPredLeft (S k) v p = 
    case v of Cons'' v' x y pxy => LBNZVecPredLeft k v' (p x) 

LBNZVecPredRight : (n:Nat) -> Vec_eqLBNZ n -> APF n -> O 
LBNZVecPredRight Z v p = 
    case v of Nil'' => p 
LBNZVecPredRight (S k) v p =
    case v of Cons'' v' x y pxy => LBNZVecPredRight k v' (p y)


lbnz_5 : (n:Nat) -> (v:Vec_eqLBNZ n) -> (p:APF n) -> ND (Equiv (LBNZVecPredLeft n v p) (LBNZVecPredRight n v p))

lbnz_5 Z v p =
    case v of Nil'' => Equiv_I p p (\pf => pf) (\pf => pf)

lbnz_5 (S k) v p =
    case v of 
     Cons'' v' x y pxy => 
        let step1 = Equiv_I (LBNZVecPredLeft k v' (p x)) (LBNZVecPredLeft k v' (p y))
                            (\pf => lbnz_E x y (\z:I => LBNZVecPredLeft k v' (p z)) pxy pf)
                            (\pf => lbnz_E y x (\z:I => LBNZVecPredLeft k v' (p z)) (proof1 y x (eq_sym x y (proof2 x y pxy))) pf)
            step2 = lbnz_5 k v' (p y)
        in 
            Equiv_trans (LBNZVecPredLeft k v' (p x)) (LBNZVecPredLeft k v' (p y)) (LBNZVecPredRight k v' (p y)) step1 step2







--------------------------------------------------------------------------------------------------------






--axiomas de van dalen derivam eq_I e eq_E 


eqVD : I -> I -> O




data Vec_eqVD : Nat -> Type where
  Nil'''  : Vec_eqVD Z
  Cons''' : Vec_eqVD n -> (x:I) -> (y:I) -> ND (eqVD x y) -> Vec_eqVD (S n)



VecVDFncLeft : (n:Nat) -> Vec_eqVD n -> AFF n -> I
VecVDFncLeft Z v f =
    case v of Nil''' => f
VecVDFncLeft (S k) v f = 
    case v of Cons''' v' x y pxy => VecVDFncLeft k v' (f x) 


VecVDFncRight : (n:Nat) -> Vec_eqVD n -> AFF n -> I
VecVDFncRight Z v f = 
    case v of Nil''' => f 
VecVDFncRight (S k) v f =
    case v of Cons''' v' x y pxy => VecVDFncRight k v' (f y)



VecVDPredLeft : (n:Nat) -> Vec_eqVD n -> APF n -> O
VecVDPredLeft Z v p =
    case v of Nil''' => p
VecVDPredLeft (S k) v p = 
    case v of Cons''' v' x y pxy => VecVDPredLeft k v' (p x) 

VecVDPredRight : (n:Nat) -> Vec_eqVD n -> APF n -> O 
VecVDPredRight Z v p = 
    case v of Nil''' => p 
VecVDPredRight (S k) v p =
    case v of Cons''' v' x y pxy => VecVDPredRight k v' (p y)













ax1 : (x:I) -> ND (eqVD x x)

ax2 : (x:I) -> (y:I) -> ND (eqVD x y) -> ND (eqVD y x)

ax3 : (x:I) -> (y:I) -> (z:I) -> ND (eqVD x y) -> ND (eqVD y z) -> ND (eqVD x z)

ax4 : (n:Nat) -> (v: Vec_eqVD n) -> (f: AFF n) -> ND (eqVD (VecVDFncLeft n v f) (VecVDFncRight n v f))

ax5 : (n:Nat) -> (v: Vec_eqVD n) -> (p: APF n) -> ND (Equiv (VecVDPredLeft n v p) (VecVDPredRight n v p))





---- axiomas de van dalen => regras ND de eq


VD_eq_I : (t:I) -> ND (eqVD t t)
VD_eq_I t = ax1 t




VD_eq_E : (t:I) -> (s:I) -> (a:I->O) -> ND (eqVD t s) -> ND (a t) -> ND (a s)
VD_eq_E t s a p_ts p_at =
    Equiv_EL (a t) (a s) (ax5 1 (Cons''' (Nil''') t s p_ts) a) p_at







----- axiomas de van dalen => eqlbnz 

VD_lbnz : (x:I) -> (y:I) -> ND (eqVD x y) -> ND (eqLBNZ x y)
VD_lbnz x y p = All2_I 1 (\X:I->O => Equiv (X x)(X y)) 
            (\X:I->O => ax5 1 (Cons''' (Nil''') x y p) X)



----- axiomas de van dalen => eq 

VD_eq : (x:I) -> (y:I) -> ND (eqVD x y) -> ND (eq x y)
VD_eq x y p = proof2 x y (VD_lbnz x y p)








