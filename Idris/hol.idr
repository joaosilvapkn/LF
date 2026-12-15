Holtype : Type

I : Holtype
O : Holtype

Arr : Holtype -> Holtype -> Holtype
Obj : Holtype -> Type

Bot : Obj O 
Neg : Obj (Arr O O)
And : Obj (Arr O (Arr O O))
Or : Obj (Arr O (Arr O O))
Imp : Obj (Arr O (Arr O O))
Equiv : Obj (Arr O (Arr O O))
All : (s:Holtype) -> Obj (Arr (Arr s O) O)
Exs : (s:Holtype) -> Obj (Arr (Arr s O) O)
Eq : (s:Holtype) -> Obj (Arr s (Arr s O))
App : (s:Holtype) -> (t:Holtype) -> (Obj (Arr s t)) -> Obj s -> Obj t 
Lam : (s:Holtype) -> (t:Holtype) -> ((Obj s) -> (Obj t)) -> Obj (Arr s t)

TrueC : (Obj O) -> Type

Eq_I : (s:Holtype) -> (e:Obj s) -> TrueC (App s O (App s (Arr s O) (Eq s) e) e)
Eq_E : (s:Holtype) -> (e:Obj s) -> (u:Obj s) -> (F: Obj s -> Obj O) -> TrueC (App s O (App s (Arr s O) (Eq s) e) u)
        -> TrueC (F e) -> TrueC (F u)

APP1 : (s:Holtype) -> (t:Holtype) -> (e:Obj (Arr s t)) -> (e':Obj (Arr s t)) -> (u:Obj s)
        -> TrueC (App (Arr s t) O (App (Arr s t) (Arr(Arr s t) O) (Eq (Arr s t)) e) e')
        -> TrueC (App t O (App t (Arr t O) (Eq t) (App s t e u)) (App s t e' u))

APP2 : (s:Holtype) -> (t:Holtype) -> (e:Obj s) -> (e':Obj s) -> (u:Obj (Arr s t))
        -> TrueC (App s O (App s (Arr s O) (Eq s) e) e')
        -> TrueC (App t O (App t (Arr t O) (Eq t) (App s t u e)) (App s t u e'))


LAM : (s : Holtype) -> (t : Holtype) -> (F : Obj s -> Obj t) -> (F' : Obj s -> Obj t) 
        -> ((x : Obj s) -> TrueC (App t O (App t (Arr t O) (Eq t) (F x)) (F' x))) 
        -> TrueC (App (Arr s t) O (App (Arr s t) (Arr (Arr s t) O) (Eq (Arr s t)) (Lam s t F)) (Lam s t F'))

BETA : (s : Holtype) -> (t : Holtype) -> (F : Obj s -> Obj t) -> (e : Obj s) 
        -> TrueC (App t O (App t (Arr t O) (Eq t) (App s t (Lam s t F) e)) (F e)) 


Eta : (s:Holtype) -> (t:Holtype) -> (e:Obj (Arr s t))
        -> TrueC (App (Arr s t) O (App (Arr s t) (Arr (Arr s t) O) (Eq (Arr s t)) (Lam s t (\x:Obj s => App s t e x))) e)

Neg_I : (p: Obj O) -> (TrueC p -> TrueC Bot) -> TrueC (App O O Neg p)
Neg_E : (p: Obj O) -> TrueC p -> TrueC (App O O Neg p) -> TrueC Bot
RAA : (p: Obj O) -> TrueC (App O O Neg (App O O Neg p)) -> TrueC p

And_I : (p: Obj O) -> (q: Obj O) -> TrueC p -> TrueC q -> TrueC (App O O (App O (Arr O O) And p) q) 
And_EL : (p: Obj O) -> (q: Obj O) -> TrueC (App O O (App O (Arr O O) And p) q) -> TrueC q
And_ER : (p: Obj O) -> (q: Obj O) -> TrueC (App O O (App O (Arr O O) And p) q) -> TrueC p

Or_IL : (p: Obj O) -> (q: Obj O) -> TrueC q -> TrueC (App O O (App O (Arr O O) And p) q)
Or_IR : (p: Obj O) -> (q: Obj O) -> TrueC p -> TrueC (App O O (App O (Arr O O) And p) q)
Or_E : (p: Obj O) -> (q: Obj O) -> (r: Obj O) -> TrueC (App O O (App O (Arr O O) And p) q) 
        -> (TrueC p -> TrueC r) -> (TrueC q -> TrueC r) -> TrueC r 

Imp_I : (p: Obj O) -> (q: Obj O) -> (TrueC p -> TrueC q) -> TrueC (App O O (App O (Arr O O) Imp p) q) 
Imp_E : (p: Obj O) -> (q: Obj O) -> TrueC (App O O (App O (Arr O O) Imp p) q)  -> TrueC p -> TrueC q


Equiv_I : (p: Obj O) -> (q: Obj O) -> (TrueC p -> TrueC q) -> (TrueC q -> TrueC p)
        -> TrueC (App O O (App O (Arr O O) Equiv p) q)
Equiv_EL : (p: Obj O) -> (q: Obj O) -> TrueC (App O O (App O (Arr O O) Equiv p) q) -> TrueC p -> TrueC q
Equiv_ER : (p: Obj O) -> (q: Obj O) -> TrueC (App O O (App O (Arr O O) Equiv p) q) -> TrueC q -> TrueC p 


All_I : (t:Holtype) -> (F:Obj t -> Obj O) -> ((x:Obj t) -> TrueC  (F x))
        -> TrueC (App (Arr t O) O (All t) (Lam t O (\x:Obj t => F x)))
      
All_E : (t:Holtype) -> (F:Obj t -> Obj O) -> (e: Obj t)
        -> TrueC (App (Arr t O) O (All t) (Lam t O (\x:Obj t => F x))) 
        -> TrueC (F e)

Exs_I : (t:Holtype) -> (F:Obj t -> Obj O) -> (e: Obj t) -> TrueC (F e)
        -> TrueC (App (Arr t O) O (Exs t) (Lam t O (\x:Obj t => F x)))

Exs_E : (t:Holtype) -> (F:Obj t -> Obj O) -> (p:Obj O)
        -> TrueC (App (Arr t O) O (All t) (Lam t O (\x:Obj t => F x)))
        -> ((x:Obj t) -> (TrueC (F x) -> TrueC p))
        -> TrueC p



NOT_BOT : TrueC (App O O Neg Bot)
NOT_BOT = Neg_I Bot (\pf: TrueC Bot => pf)


EQ_REFL : (t:Holtype) -> (e:Obj t) -> TrueC (App t O (App t (Arr t O) (Eq t) e) e)
EQ_REFL = (\t:Holtype => \e: Obj t => Eq_I t e)

EQ_SYM : (t:Holtype) -> (e:Obj t) -> (u:Obj t) -> TrueC (App t O (App t (Arr t O) (Eq t) e) u) -> TrueC (App t O (App t (Arr t O) (Eq t) u) e)
EQ_SYM = (\t:Holtype => \e: Obj t => \u: Obj t => \pf: TrueC (App t O (App t (Arr t O) (Eq t) e) u) =>
            Eq_E t e u (\y:Obj t => (App t O (App t (Arr t O) (Eq t) y) e)) pf (Eq_I t e)
        )

EQ_TRANS : (t:Holtype) -> (e:Obj t) -> (u:Obj t) -> (r:Obj t) -> TrueC (App t O (App t (Arr t O) (Eq t) e) u) -> TrueC (App t O (App t (Arr t O) (Eq t) u) r)
            -> TrueC (App t O (App t (Arr t O) (Eq t) e) r)
EQ_TRANS = (\t:Holtype => \e: Obj t => \u: Obj t => \r: Obj t => \pf1: TrueC (App t O (App t (Arr t O) (Eq t) e) u) => \pf2: TrueC (App t O (App t (Arr t O) (Eq t) u) r) =>
            Eq_E t u r (\y:Obj t => (App t O (App t (Arr t O) (Eq t) e) y)) pf2 pf1
            )   


IMP_TO_EQUIV : (p:Obj O) -> (q:Obj O) -> TrueC (App O O (App O (Arr O O) Imp p) q) -> TrueC (App O O (App O (Arr O O) Imp q) p) -> TrueC (App O O (App O (Arr O O) Equiv p) q)
IMP_TO_EQUIV = (\p:Obj O => \q:Obj O => \pf1: TrueC (App O O (App O (Arr O O) Imp p) q) => \pf2: TrueC (App O O (App O (Arr O O) Imp q) p) => 
                    Equiv_I p q (\hp : TrueC p => Imp_E p q pf1 hp) (\hq : TrueC q => Imp_E q p pf2 hq)
                )

EQUIV_REFL : (p:Obj O) -> TrueC (App O O (App O (Arr O O) Equiv p) p)
EQUIV_REFL = (\p:Obj O => Equiv_I p p (\pf: TrueC p => pf) ((\pf: TrueC p => pf)))


EQUIV_SYM : (p : Obj O) -> (q : Obj O) -> TrueC (App O O (App O (Arr O O) Equiv p) q) -> TrueC (App O O (App O (Arr O O) Equiv q) p)
EQUIV_SYM = (\p : Obj O => \q : Obj O => \pf : TrueC (App O O (App O (Arr O O) Equiv p) q) => 
                Equiv_I q p (\hq : TrueC q => Equiv_ER p q pf hq) (\hp : TrueC p => Equiv_EL p q pf hp))

EQUIV_TRANS : (p : Obj O) -> (q : Obj O) -> (r : Obj O) -> TrueC (App O O (App O (Arr O O) Equiv p) q) -> TrueC (App O O (App O (Arr O O) Equiv q) r) ->
        TrueC (App O O (App O (Arr O O) Equiv p) r)
EQUIV_TRANS =
        (\p : Obj O => \q : Obj O => \r : Obj O => \pf1 : TrueC (App O O (App O (Arr O O) Equiv p) q) => \pf2 : TrueC (App O O (App O (Arr O O) Equiv q) r) =>
            Equiv_I p r (\hp : TrueC p => Equiv_EL q r pf2 (Equiv_EL p q pf1 hp)) (\hr : TrueC r => Equiv_ER p q pf1 (Equiv_ER q r pf2 hr)))



EQ_TO_EQUIV : (p:Obj O) -> (q:Obj O) -> TrueC (App O O (App O (Arr O O) (Eq O) p) q) -> TrueC (App O O (App O (Arr O O) Equiv p) q)
EQ_TO_EQUIV = \p:Obj O => \q:Obj O => \pf:TrueC (App O O (App O (Arr O O) (Eq O) p) q) => IMP_TO_EQUIV p q 
        (Eq_E O p q (\z:Obj O => App O O (App O (Arr O O) Imp p) z) pf (Imp_I p p (\pf_p : TrueC p => pf_p))) 
        (Eq_E O q p (\z:Obj O => App O O (App O (Arr O O) Imp q) z) (EQ_SYM O p q pf) (Imp_I q q (\pf_q : TrueC q => pf_q)))



EQ_TO_EQUIV2 : (p:Obj O) -> (q:Obj O) -> TrueC (App O O (App O (Arr O O) (Eq O) p) q) -> TrueC (App O O (App O (Arr O O) Equiv p) q)
EQ_TO_EQUIV2 = \p:Obj O => \q:Obj O => \pf:TrueC (App O O (App O (Arr O O) (Eq O) p) q) => IMP_TO_EQUIV p q 
        (Eq_E O p q (\z:Obj O => App O O (App O (Arr O O) Imp p) z) pf (Imp_I p p (\pf_p : TrueC p => pf_p))) 
        (Eq_E O q p (\z:Obj O => App O O (App O (Arr O O) Imp q) z) (EQ_SYM O p q pf) (Imp_I q q (\pf_q : TrueC q => pf_q)))


Leibniz : (t : Holtype) -> Obj t -> Obj t -> Obj O
Leibniz t e u = App (Arr (Arr t O) O) O (All (Arr t O))  
        (Lam (Arr t O) O (\p : Obj (Arr t O) => App O O (App O (Arr O O) Equiv (App t O p e)) (App t O p u)))



EQ_LBNZ : (t:Holtype) -> (e:Obj t) -> (u:Obj t) -> TrueC (App t O (App t (Arr t O) (Eq t) e) u) -> TrueC (Leibniz t e u)
EQ_LBNZ = \t:Holtype => \e:Obj t => \u:Obj t => \pf: TrueC (App t O (App t (Arr t O) (Eq t) e) u) => 
        All_I (Arr t O) (\x:Obj (Arr t O) => App O O (App O (Arr O O) Equiv (App t O x e)) (App t O x u)) 
        (\x:Obj (Arr t O) => EQ_TO_EQUIV (App t O x e) (App t O x u) (APP2 t O e u x pf)) 


LBNZ_EQ : (t:Holtype) -> (e:Obj t) -> (u:Obj t) -> TrueC (Leibniz t e u) -> TrueC (App t O (App t (Arr t O) (Eq t) e) u)
LBNZ_EQ = \t:Holtype => \e:Obj t => \u:Obj t => \pf: TrueC (Leibniz t e u) => 
        Equiv_EL (App t O (App t (Arr t O) (Eq t) e) e) (App t O (App t (Arr t O) (Eq t) e) u) 
            (All_E (Arr t O) (\x:Obj (Arr t O) => App O O (App O (Arr O O) Equiv (App t O x e)) (App t O x u)) (App t (Arr t O) (Eq t) e) pf)
            (Eq_I t e)


FuncExt : (s:Holtype) -> (t:Holtype) -> Obj (Arr s t) -> Obj (Arr s t) -> Obj O 
FuncExt s t f g = App (Arr s O) O (All s) (Lam s O (\z: Obj s => App t O (App t (Arr t O) (Eq t) (App s t f z)) (App s t g z)))


EQ_FNCEXT : (s:Holtype) -> (t:Holtype) -> (f:Obj (Arr s t)) -> (g:Obj (Arr s t)) 
        -> TrueC (FuncExt s t f g) -> TrueC (App (Arr s t) O (App (Arr s t) (Arr (Arr s t) O) (Eq (Arr s t)) f) g)
EQ_FNCEXT = \s:Holtype => \t:Holtype => \f:Obj (Arr s t) => \g:Obj (Arr s t) => \pf: TrueC (FuncExt s t f g) =>
        EQ_TRANS (Arr s t) f (Lam s t (\y:Obj s => App s t g y)) g 
            (EQ_TRANS (Arr s t) f (Lam s t (\y:Obj s => App s t f y)) (Lam s t (\y:Obj s => App s t g y))
                (EQ_SYM (Arr s t) (Lam s t (\y:Obj s => App s t f y)) f (Eta s t f))
                (LAM s t (\y:Obj s => (App s t f y)) (\y:Obj s => (App s t g y)) 
                    (\y:Obj s => All_E s (\x:Obj s => App t O (App t (Arr t O) (Eq t) (App s t f x)) (App s t g x)) y pf)
                )
            )
            (Eta s t g)

FNCEXT_EQ : (s:Holtype) -> (t:Holtype) -> (f:Obj (Arr s t)) -> (g:Obj (Arr s t)) 
        -> TrueC (App (Arr s t) O (App (Arr s t) (Arr (Arr s t) O) (Eq (Arr s t)) f) g) -> TrueC (FuncExt s t f g)
FNCEXT_EQ = \s:Holtype => \t:Holtype => \f:Obj (Arr s t) => \g:Obj (Arr s t) => \pf: TrueC (App (Arr s t) O (App (Arr s t) (Arr (Arr s t) O) (Eq (Arr s t)) f) g) =>
        All_I s (\x:Obj s => App t O (App t (Arr t O) (Eq t) (App s t f x)) (App s t g x)) 
            (\x:Obj s => APP1 s t f g x pf)



Leibniz2 : (t : Holtype) -> Obj t -> Obj t -> Obj O
Leibniz2 t e u = App (Arr (Arr t O) O) O (All (Arr t O)) (Lam (Arr t O) O (\p : Obj (Arr t O) => App O O (App O (Arr O O) (Eq O) (App t O p e)) (App t O p u)))

EQ_LBNZ2 : (t:Holtype) -> (e:Obj t) -> (u:Obj t) -> TrueC (App t O (App t (Arr t O) (Eq t) e) u) -> TrueC (Leibniz2 t e u)

EQ_LBNZ2 = \t:Holtype => \e:Obj t => \u:Obj t => \pf:TrueC (App t O (App t (Arr t O) (Eq t) e) u) =>
    All_I (Arr t O) (\p:Obj (Arr t O) => App O O (App O (Arr O O) (Eq O) (App t O p e)) (App t O p u))
      (\p:Obj (Arr t O) => APP2 t O e u p pf)


LBNZ2_EQ : (t:Holtype) -> (e:Obj t) -> (u:Obj t) -> TrueC (Leibniz2 t e u) -> TrueC (App t O (App t (Arr t O) (Eq t) e) u)
LBNZ2_EQ = \t:Holtype => \e:Obj t => \u:Obj t => \pf:TrueC (Leibniz2 t e u) =>
        Equiv_EL (App t O (App t (Arr t O) (Eq t) e) e) (App t O (App t (Arr t O) (Eq t) e) u)
            (EQ_TO_EQUIV (App t O (App t (Arr t O) (Eq t) e) e) (App t O (App t (Arr t O) (Eq t) e) u)
                (All_E (Arr t O) (\x:Obj (Arr t O) => App O O (App O (Arr O O) (Eq O) (App t O x e)) (App t O x u)) (App t (Arr t O ) (Eq t) e) pf)
            )
            (Eq_I t e)

            


Leibniz2' : (t : Holtype) -> (s : Holtype) -> Obj t -> Obj t -> Obj O
Leibniz2' t s e u = App (Arr (Arr t s) O) O (All (Arr t s)) (Lam (Arr t s) O (\p : Obj (Arr t s) => App s O (App s (Arr s O) (Eq s) (App t s p e)) (App t s p u)))

EQ_LBNZ2' : (t:Holtype) -> (s:Holtype) -> (e:Obj t) -> (u:Obj t) -> TrueC (App t O (App t (Arr t O) (Eq t) e) u) -> TrueC (Leibniz2' t s e u)

EQ_LBNZ2' = \t:Holtype => \s:Holtype => \e:Obj t => \u:Obj t => \pf:TrueC (App t O (App t (Arr t O) (Eq t) e) u) =>
    All_I (Arr t s) (\p:Obj (Arr t s) => App s O (App s (Arr s O) (Eq s) (App t s p e)) (App t s p u))
      (\p:Obj (Arr t s) => APP2 t s e u p pf)



LBNZ2'_EQ : (t:Holtype) -> (s:Holtype)-> (e:Obj t) -> (u:Obj t) -> TrueC (Leibniz2' t s e u) -> TrueC (App t O (App t (Arr t O) (Eq t) e) u)
LBNZ2'_EQ = \t:Holtype => \s:Holtype => \e:Obj t => \u:Obj t => \pf:TrueC (Leibniz2 t e u) =>
        Equiv_EL (App t O (App t (Arr t O) (Eq t) e) e) (App t O (App t (Arr t O) (Eq t) e) u)
            (EQ_TO_EQUIV (App t O (App t (Arr t O) (Eq t) e) e) (App t O (App t (Arr t O) (Eq t) e) u)
                (All_E (Arr t s) (\x:Obj (Arr t s) => App s O (App s (Arr s O) (Eq s) (App t O x e)) (App t O x u)) (App t (Arr t O ) (Eq t) e) pf)
            )
            (Eq_I t e)

