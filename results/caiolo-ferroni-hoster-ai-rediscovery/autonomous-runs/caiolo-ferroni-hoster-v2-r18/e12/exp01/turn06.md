```python
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial
from functools import lru_cache

# A rank-six tipless spike with six finite slope sets S_i:
# columns e_i+a*1, a in S_i. A transversal is dependent iff sum(a)=-1.
# D counts these dependent transversals. Temporarily allow formal D.
r=6
def add(a,b,c=1):
    for j,u in enumerate(b): a[j]+=c*u
def conv(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        for j,d in enumerate(b): v[i+j]+=c*d
    return v
def gamma(a,n):
    a=a[:]; g=[]
    for i in range(n//2+1):
        g.append(a[i])
        for j in range(n-2*i+1): a[i+j]-=g[-1]*comb(n-2*i,j)
    assert not any(a)
    return g
def elem(ss):
    h=[1]
    for s in ss: h=conv(h,[1,s])
    return h
def spike(ss,D):
    E=elem(ss)
    # Downward containment counts per fixed flat; multiplicities are separate.
    states=[]
    def put(name,k,m,row):
        states.append((name,k,m,row))
    for k in range(r-1):
        put(('g',k),k,E[k],{('g',j):comb(k,j) for j in range(k)})
    for k in range(1,r-1):
        for I in combinations(range(r),k):
            e=elem([ss[i] for i in I])
            row={('g',j):v for j,v in enumerate(e)}
            for j in range(1,k):
                for L in combinations(I,j): row['a',L]=1
            put(('a',I),k+1,1,row)
    for k,m in [(r-1,E[r-1]-r*D),(r,D)]:
        put(('h',k),r-1,m,{('g',j):comb(k,j) for j in range(r-1)})
    put(('top',),r,1,{key:m for key,k,m,row in states})
    states.sort(key=lambda t:t[1])
    ix={s[0]:i for i,s in enumerate(states)}
    ranks=[s[1] for s in states]
    up=[{} for s in states]
    T=[[(-1)**k]*(k+1) for k in range(r+1)]
    J=[]
    for i,(name,k,m,row) in enumerate(states):
        v=[int(k==0)]+[0]*k
        for key,c in row.items():
            j=ix[key]; up[j][i]=c
            add(v,conv(J[j],T[k-ranks[j]]),-c)
        J.append(v)
    H=[None]*len(states)
    A=[[0]*(r+1) for i in range(r+1)]
    for i in reversed(range(len(states))):
        _,k,m,_=states[i]; z=r-k
        h=[0]*z+[(-1)**z*m]
        b=[0]*(z+1)
        for j,c in up[i].items():
            p=ranks[j]-k
            add(h,conv(T[p],H[j]),-c)
            add(b,H[j],(-1)**p*c)
        H[i]=h; add(b,h)
        add(A[k],conv(J[i],b))
    return [gamma(a,r) for a in A],gamma(H[0],r-1)

def at(G,Q):
    return [sum(c*Q**i for i,c in enumerate(v)) for v in zip(*G)]
def diff(A,B):
    return [[x-y for x,y in zip(a,b)] for a,b in zip(A,B)]
D2=sum(comb(6,k) for k in range(7) if k%2)
G,h=spike([2]*6,D2)
assert h==[155,3787,5570] and G[-1]==[155,4017,8411,1415]
# Every ordinary base flag count is multi-affine symmetric in the s_i,
# plus a constant times D: choose its last graph before the first apex flat,
# or choose its graph hyperplane (r-1 or r points). Cone flag lifts only
# depend on ranks, so the same holds for each gamma and Q coefficient.
base=[spike([2]*6,0)[0]]
for i in range(1,6): base.append(spike([3]*i+[2]*(6-i),0)[0])
inc=diff(spike([2]*6,1)[0],base[0])
assert inc==diff(spike([6,3,2,5,8,7],1)[0],spike([6,3,2,5,8,7],0)[0])
# coeff_e[i] multiplies e_i(s_1-2,...,s_6-2). There is no degree-6 term.
coeff=[]
for i in range(6):
    v=[row[:] for row in base[i]]
    for j,c in enumerate(coeff):
        for a,b in zip(v,c): add(a,b,-comb(i,j))
    coeff.append(v)
def reconstructed(ss,D):
    E=elem([s-2 for s in ss])
    return [[sum(E[l]*coeff[l][k][i] for l in range(6))+D*inc[k][i]
             for i in range(4)] for k in range(7)]
for ss,d in [([2]*6,32),([19,5,2,3,7,9],45),([11]*6,11**5)]:
    assert reconstructed(ss,d)==spike(ss,d)[0]

# D lies between 0 and e5(ss)/6 by solving for each missing coordinate.
# Certify a common three-cut pattern across the two endpoints, across
# every elementary coefficient in s_i-2, and across all real Q>=2.
def shiftedQ(G,L):
    return [[sum(comb(i,j)*L**(i-j)*G[i][k] for i in range(j,7))
             for k in range(4)] for j in range(7)]
def endpoints(L):
    R=[]
    for hi in (0,1):
        for j in range(6):
            w=hi*comb(6-j,5-j)*2**(5-j) # coeff of e_j in e5(2+u)
            G=[[6*a+w*b for a,b in zip(row,dr)] for row,dr in zip(coeff[j],inc)]
            R.append((hi,j,shiftedQ(G,L)))
    return R
def ev(v,t):
    n,d=t.numerator,t.denominator
    return sum(c*n**i*d**(3-i) for i,c in enumerate(v))
def works(R,t,sg):
    return (all(sg*ev(v,t)>=0 for hi,j,rows in R for v in rows)
            and all(sg*ev(rows[0],t)>0 and sg*ev(rows[6],t)>0
                    for hi,j,rows in R if j==0))
def find(R):
    cuts=[]; sg=-1
    for p in range(-12,10):
        for z in range(128,256):
            t=-F(z,128)*F(2)**p
            if works(R,t,sg):
                cuts.append(t); sg=-sg
                if len(cuts)==3: return cuts
    return cuts
for L in (2,4,8):
    R=endpoints(L)
    C=find(R)
    print("both transversal endpoints, six elementary terms, Q >=",L,
          "uniform alternating cuts from zero",list(map(str,C)),flush=True)
    if len(C)==3:
        for t,sg in zip([F(0)]+C,[1,-1,1,-1]):
            vals=[sg*ev(v,t) for _,_,rows in R for v in rows]
            assert min(vals)>=0 and works(R,t,sg)
            print("  t",t,"min signed integer coefficient",min(vals),
                  "#strict",sum(x>0 for x in vals),"of",len(vals),
                  "constant-term signed values at two endpoints",
                  [sg*ev(rows[0],t) for hi,j,rows in R if j==0],flush=True)
        break

import sympy as sp
t=sp.symbols('t')
for p in (2,3,5,7,11):
    D=sum(comb(6,k) for k in range(7) if (k+1)%p==0)
    G,h=spike([2]*6,D)
    def st(v):
        P=sp.Poly.from_list(v[::-1],t,domain=sp.QQ)
        S=P.sturm()
        def var(L):
            L=[x>0 for x in L if x]
            return sum(int(a!=b) for a,b in zip(L,L[1:]))
        return (P.gcd(P.diff()).degree(),var([s.LC()*(-1)**s.degree() for s in S]),
                var([s.TC() for s in S]))
    print("two slopes char",p,"D",D,"J",G[-1],"Sturm J,Q=p",st(G[-1]),st(at(G,p)),flush=True)
```
