```python
from itertools import product, permutations
from math import comb
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Strengthen the eight-point certificate before applying it to the three-
# pattern pair roots. Split an eight-point antichain on a tag in a shattered
# four-set U. BOTH seven-point slices shatter Y=U-tag. The lower slice cannot
# contain Y, and the upper slice cannot contain its seven-point complement.
# If U is absent the upper slice therefore earns 1/5; if U^c is absent the
# lower earns 1/5. Average over the four tags in U out of eight. Each paid
# seven-point triple has a unique extension by the distinguished tag.
W8 = (280,245,200,140,56)
assert Fraction(1,5)*4/8 == Fraction(28,280)
W9 = (252,224,189,144,84)
W7 = (105,90,70,42)
def le(a,b): return a&b==a
def on(f,u): return (f>>u)&1
def flag_options(k,F,Dc):
    # F = tags realizing the full trace; Dc = tags realizing the empty
    # trace. A nonshattering union must miss at least one trace class.
    if k==0: return (254,) if F==Dc==7 else ()
    if k>4: return (0,)
    out=[]
    for f,mx in monotone:
        if any(on(f,u) and not ((F&u) and (Dc&u)) for u in range(1,8)):
            continue
        if sum(bool(u&F) and bool(u&Dc) for u in mx) > (1<<k)-2:
            continue
        out.append(f)
    return out
monotone=[]
for f in range(0,256,2):
    if any(on(f,i) and not on(f,j) for i in range(1,8) for j in range(1,8) if le(i,j)):
        continue
    mx=[i for i in range(8) if not on(f,i) and
        all(on(f,j) for j in range(8) if i!=j and le(i,j))]
    monotone.append((f,mx))

def run(missing):
    tags=[t for t in range(4) if t!=missing]
    bit={t:1<<i for i,t in enumerate(tags)}
    pairs=[(a,b) for a,b in permutations(tags,2) if le(a,b)]
    halves=[tuple(sum(bit[t] for t in tags if bool(t&x)==v) for v in (False,True))
            for x in (1,2)]
    def has(m,t): return int(bool(m&bit.get(t,0)))
    # Status at a core mask: D=tags having a subset member, F=tags
    # having a superset member. Their intersection is EXACT membership.
    states=[(D,F) for D,F in product(range(8),repeat=2)
            if not any(has(D,a) and has(F,b) for a,b in pairs)]
    flags={(k,F,C):flag_options(k,F,C) for k,F,C in product(range(8),repeat=3)}
    names={}; rhs=[]; eq=[]
    def row(s,b=0,e=False):
        if s not in names:
            names[s]=len(rhs); rhs.append(b); eq.append(e)
        return names[s]
    rr=[]; cc=[]; dd=[]; cost=[]; gp=[]
    norm=[row(('total',k),comb(7,k),True) for k in range(8)]
    ex=[row(('exception',x)) for x in range(3)]
    def mono(k,name,value,last,up=False):
        if not value: return
        s=-1 if up else 1
        if k:
            put(row(('mon',name,k-1)),s*comb(7,k-1))
        if k<last:
            put(row(('mon',name,k)),-s*comb(7,k+1))
    # Chains of tag patterns and core ranks; probabilities are exact
    # multiples of 1/105 when permuting the seven core coordinates.
    chains=[]
    for i,j in permutations(range(9),2):
        k=t=0; ch={(k,t)}
        for v in range(9):
            if v==i: t|=1
            elif v==j: t|=2
            else: k+=1
            ch.add((k,t))
        chains.append(ch)
    chainterms={(k,m):[(row(('chain',j),105),
                         sum(has(m,t) for t in tags if (k,t) in ch)*(105//comb(7,k)))
                        for j,ch in enumerate(chains) if any(has(m,t) and (k,t) in ch for t in tags)]
                for k,m in product(range(8),repeat=2)}
    for k in range(8):
        for (D,F),(Dc,Fc) in product(states,repeat=2):
            M=D&F; Mc=Dc&Fc
            if (k==0 and (F!=7 or Dc!=7)) or (k==7 and (D!=7 or Fc!=7)): continue
            # An individual slice member equal to the empty core or full
            # core must constitute the whole slice.
            if k in (0,7) and M&Mc: continue
            for f in flags[k,F,Dc]:
                ent={}
                def put(r,a):
                    if a: ent[r]=ent.get(r,0)+a
                put(norm[k],1)
                if k<4:
                    put(row(('complement',k,D,F,Dc,Fc),0,True),1)
                else:
                    put(row(('complement',7-k,Dc,Fc,D,F),0,True),-1)
                for u in range(1,8):
                    # Downward/upward closure holds for BOTH the conjunction
                    # and disjunction of the endpoint events for any union.
                    mono(k,('Fany',u),bool(F&u),7)
                    mono(k,('Fall',u),F&u==u,7)
                    mono(k,('Dany',u),bool(D&u),7,True)
                    mono(k,('Dall',u),D&u==u,7,True)
                    if k<=4: mono(k,('sh',u),on(f,u),4)
                n=M.bit_count()
                put(row(('sizehi',),114),n); put(row(('sizelo',),-25),-n)
                if k==1: put(row(('vary',),-7),-on(f,7))
                for t in tags:
                    b=bit[t]; h=on(f,b)
                    put(row(('seven',t)),105*has(M,t)-(W7[k]*h if k<4 else 0)
                        +21*int(k==3 and h and not((M|Mc)&b)))
                    # All three fibers are nonempty; expected counts on a
                    # rank are not allowed to fabricate an empty fiber.
                    put(row(('nonempty',t),-1),-has(M,t))
                for a,b in pairs:
                    aa,bb=bit[a],bit[b]
                    # Collapse two comparable tag patterns into one genuine
                    # eight-point antichain. Include separate refunds for
                    # each absent endpoint of every shattered four-set.
                    v=280*(has(M,a)+has(M,b))
                    if k<=4:
                        h=on(f,aa|bb)
                        v-=W8[k]*h
                        if k==4: v+=28*h*(2-has(M,a)-has(Mc,b))
                    if k<4:
                        h=on(f,aa)&on(f,bb)
                        v-=W8[k+1]*h
                        if k==3: v+=28*h*(2-has(M,b)-has(Mc,a))
                    put(row(('eight',a,b)),v)
                for r,z in chainterms[k,M]: put(r,z)
                v=-252*n
                if k<=4:
                    h=on(f,7)
                    v+=W9[k]*h
                    if k==4 and h and not(has(M,0) or has(Mc,3)):
                        v-=42; put(ex[0],-1)
                if k<=3:
                    for x,(a,b) in enumerate(halves,1):
                        h=on(f,a)&on(f,b)
                        v+=W9[k+1]*h
                        if k==3 and h and not(has(M,x) or has(Mc,3^x)):
                            v-=42; put(ex[x],-1)
                j=len(cost)
                rr.extend(ent); cc.extend([j]*len(ent)); dd.extend(ent.values())
                cost.append(v); gp.append(k)
    A=coo_matrix((dd,(rr,cc)),shape=(len(rhs),len(cost))).tocsr()
    eq=np.array(eq,dtype=bool); rhs=np.array(rhs,dtype=np.int64)
    cost=np.asarray(cost,dtype=np.int64); gp=np.asarray(gp)
    print("missing tag, LP dimensions, nonzeros:",missing,A.shape,A.nnz,flush=True)
    for x in range(3):
        rhs[ex[x]]=-1
        res=linprog(cost,A_ub=A[~eq],b_ub=rhs[~eq],A_eq=A[eq],b_eq=rhs[eq],
                    bounds=(0,None),method='highs',options={'time_limit':30})
        if res.success:
            den=1000000
            price=np.zeros(len(rhs),dtype=np.int64)
            price[eq]=np.rint(den*res.eqlin.marginals).astype(np.int64)
            price[~eq]=np.minimum(0,np.rint(den*res.ineqlin.marginals)).astype(np.int64)
            rc=den*cost-A.T@price
            for k in range(8):
                price[norm[k]]+=rc[gp==k].min()
            assert (den*cost>=A.T@price).all() and (price[~eq]<=0).all()
            bound=Fraction(int(rhs@price),den)
            print("exception tag",x,"exact dual lower bound",bound,
                  "CERTIFIED" if bound>=0 else "OPEN",flush=True)
            if bound>=0:
                print("nonzero dual numerators:",[(s,int(price[r])) for s,r in names.items()
                                                  if price[r]],"denominator",den,flush=True)
        else:
            print("exception tag",x,"OPEN:",res.message,flush=True)
        rhs[ex[x]]=0
for missing in (0,1):
    run(missing)
```
