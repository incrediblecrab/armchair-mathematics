```python
from itertools import combinations_with_replacement, product
from collections import Counter
from functools import lru_cache
from math import comb, factorial
from fractions import Fraction
import sympy as sp

# Enumerate in information-atom coordinates: p_ij are pair atoms,
# t_ijk triple atoms, q the four-way atom. D=-p12-p34-t134-t234.
# For D=1, put w=p12, i=p34+t134, j=p34+t234. Then
# p34=w+i+j+1, t134=-w-j-1, t234=-w-i-1.
# Subtract V, w U_{3,4}, i U_{2,234}, j U_{2,134}. The residual
# atoms are nonnegative on exactly the following eleven supports.
A=(1,2,4,8,5,9,6,10,7,11,15)
V=tuple(0 if not J else 2 if J.bit_count()==1 else
        3 if J.bit_count()==2 and J!=12 else 4 for J in range(16))
def perm(J,h):
    if h&1: J=(J&12)|((J&1)<<1)|((J&2)>>1)
    if h&2: J=(J&3)|((J&4)<<1)|((J&8)>>1)
    return J
perms=[[A.index(perm(a,h)) for a in A] for h in range(4)]
def profile(w,i,j,v):
    return tuple(V[J]+w*min(3,J.bit_count())+i*min(2,(J&14).bit_count())
                 +j*min(2,(J&13).bit_count())+sum(c for a,c in zip(A,v) if a&J)
                 for J in range(16))
counts=Counter()
chosen={}
def keep(key,score,data):
    if key not in chosen or score>chosen[key][0]:
        chosen[key]=(score,data)
for w in range(4):
    for i in range(6):
        for j in range(i,6):
            left=10-3*w-2*(i+j)
            if left<0: continue
            for L in combinations_with_replacement(range(11),left):
                v=[0]*11
                for a in L: v[a]+=1
                if min(v[:4]) and len(set(v[:4]))==4: continue
                if any([v[k] for k in perms[h]]<v for h in
                       ((1,2,3) if i==j else (2,))): continue
                counts[w]+=1
                s=tuple(2+w+i*bool(b&14)+j*bool(b&13)+sum(c for a,c in zip(A,v) if a&b)
                        for b in (1,2,4,8))
                data=(w,i,j,tuple(v))
                keep("single spread",(max(s)-min(s),len(set(s)),sum(s),data),data)
                keep("many interactions",(sum(c>0 for c in v)+bool(w)+bool(i)+bool(j),
                                          len(set(s)),max(s)-min(s),data),data)
                keep("high shared rank",(sum(s),len(set(s)),data),data)
print("remaining D=1 orbits by w:",sorted(counts.items()),"total",sum(counts.values()),flush=True)
print("extremal representatives:",{k:v[1] for k,v in chosen.items()},flush=True)

def orbit_solver(f):
    r=f[15]
    s=tuple(f[1<<b] for b in range(4))
    # A flat in the restriction to J has whole blocks I and d_b
    # free points outside I. Its lower interval is L(M_I) x B_sum(d).
    shapes={}
    for J in range(1,16):
        for I in range(J):
            if I&~J: continue
            bs=[b for b in range(4) if (J^I)>>b&1]
            tests=[([k for k,b in enumerate(bs) if T>>b&1], f[I|T]-f[I])
                   for T in range(1,16) if not T&~(J^I)]
            terms=[]
            for d in product(*(range(f[I|(1<<b)]-f[I]) for b in bs)):
                if all(sum(d[k] for k in ks)<lim for ks,lim in tests):
                    terms.append((sum(d),tuple(zip(bs,d))))
            if terms: shapes[I,J]=terms
    def solve(n):
        bits=(sum(n)+r+1).bit_length()*r+2
        B=1<<bits
        Q=[1,1]
        for h in range(2,r+1): Q.append(Q[-1]-B*Q[-2])
        weights={}
        binoms=[[comb(n[b],k) for k in range(s[b]+1)] for b in range(4)]
        for (I,J),terms in shapes.items():
            W={}
            for k,bd in terms:
                z=1
                for b,d in bd: z*=binoms[b][d]
                W[k]=W.get(k,0)+z
            weights.setdefault(J,[]).append((I,tuple(W.items())))
        @lru_cache(None)
        def poly(J,q,dual=False):
            rank=f[J]+q
            if rank==0: return 1
            acc=0
            for l in range(q):
                h=q-l
                acc+=(-1 if h%2==0 else 1)*comb(q,l)*Q[h-dual]*poly(J,l)
            for I,W in weights.get(J,()):
                for k,v in W:
                    for l in range(q+1):
                        h=rank-f[I]-k-l
                        assert h>0
                        acc+=(-1 if h%2==0 else 1)*v*comb(q,l)*Q[h-dual]*poly(I,k+l)
            return acc
        packed=poly(15,0,True)
        g=[]
        for _ in range((r-1)//2+1):
            g.append(packed%(1<<bits))
            packed>>=bits
        assert packed==0 and min(g)>0
        return tuple(g)
    return solve

def sturm(g):
    x=sp.Symbol("t")
    p=sp.Poly.from_list(list(g[::-1]),gens=x,domain=sp.QQ)
    out=[]
    for q,mult in p.sqf_list()[1]:
        chain=q.sturm()
        def var(L):
            S=[sp.sign(a) for a in L if a]
            return sum(a!=b for a,b in zip(S,S[1:]))
        out.append((q.degree(),mult,var([(-1)**a.degree()*a.LC() for a in chain]),
                    var([a.TC() for a in chain])))
    return out

# A chain of strict whole-block mask inclusions uses at most r-1
# binomial choices in total (k < f(J)-f(I)); degree in u <= 2(r-1).
# Finite differences give the true degree and rational leading
# coefficient of every g_j, without relying on a large-u heuristic.
Dmax=26
for label,(_,data) in chosen.items():
    f=profile(*data)
    assert f[15]==14 and f[1]+f[2]+f[12]+f[7]+f[11]-sum(f[a] for a in (3,5,9,6,10))==1
    assert all(f[a]+f[b]>=f[a|b]+f[a&b] for a in range(16) for b in range(16))
    solve=orbit_solver(f)
    s=tuple(f[1<<b] for b in range(4))
    for ray in ((2,1,-1,0),(-1,0,2,1)):
        def sizes(u):
            return tuple(s0+(u**a if a>=0 else 0) for s0,a in zip(s,ray))
        values=[solve(sizes(u)) for u in range(Dmax+2)]
        leads=[]
        for col in zip(*values):
            dif=list(col)
            for k in range(Dmax+1):
                if not any(dif): break
                lead=(k,Fraction(dif[0],factorial(k)))
                dif=[b-a for a,b in zip(dif,dif[1:])]
            assert not any(dif)
            leads.append(lead)
        leadrat=[]
        for j in range(1,6):
            d0,a0=leads[j-1]; d1,a1=leads[j]; d2,a2=leads[j+1]
            assert 2*d1==d0+d2
            leadrat.append(a1*a1*comb(6,j-1)*comb(6,j+1)/(a0*a2*comb(6,j)**2))
        u=10**5
        g=solve(sizes(u))
        near=min(range(1,6),key=lambda j:Fraction(g[j]**2*comb(6,j-1)*comb(6,j+1),
                                                  g[j-1]*g[j+1]*comb(6,j)**2))
        print(label,"f",f,"ray",ray,"degrees",[a for a,b in leads],
              "min limiting normalized Newton ratio",str(min(leadrat)),
              "closest finite Newton index",near,"Sturm at",u,sturm(g),flush=True)
```
