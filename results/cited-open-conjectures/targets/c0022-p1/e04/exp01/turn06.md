```python
import sympy as S
from collections import Counter

# Strengthen the catalogue filter at d=8, r=2. Only i=6 can beat R8.
# A reversal requires t=u2<1/8 and p=u1>(13+49*t)/36.
# Try to rule out even the unlisted covers, using necessary conditions only.
x,y = S.symbols("x y")
Q = S.Rational
def P(f): return S.Poly(f,x,domain=S.QQ)
X = P(x)
p0 = (13+49*x)/36

# delta=1/k, s=c2/k, L=(a1+1)/k. Recurrence at shell 1 gives
# L=p-(1-p)(t+delta)/(p-t). At any shell h>=2, a_h>=a1+1-c_h:
# count the common neighbours of an edge from shell h-1 to shell h.
# Applying this at h=2 and using u3>0 gives
# s < t(1-p)(t+delta)/(p-t)^2. In particular delta<=s<t.
#
# If there is a local independent triple, inclusion-exclusion gives
# 3*(L-s+delta)<=1. Combining the preceding inequalities then forces G<0.
p,t,z = S.symbols("p t z")
G = (3*(p*p-t)*(p-t)-3*t*t*(1-p)-(p-t)**2
     +3*z*((p-t)**2-p*(1-p)))
def positive_throughout(f):
    v=P(f)
    if v.is_zero: return False
    return v.eval(0)>0 and v.eval(Q(1,8))>0 and v.count_roots(0,Q(1,8))==0

# Exact large-k exclusion: positivity coefficientwise after p=p0+y.
def large_k_ok(delta):
    g=S.Poly(G.subs({t:x,p:p0+y,z:delta}).expand(),y)
    return all(positive_throughout(c) for c in g.all_coeffs())

assert large_k_ok(0)
K=next(k for k in (32,64,128,256,512,1024) if large_k_ok(Q(1,k)))
print("All k >=",K,"excluded for a local independent triple by G>0",
      "(G affine in delta, each coefficient in y positive on [0,1/8]).",flush=True)

# Exact open sign cells on a rational interval; never use decimal roots.
def possible(fs,l,r):
    if l>=r or any(f.is_zero for f in fs): return False
    if any(f.degree()==0 and f.LC()<=0 for f in fs): return False
    fs=[f for f in fs if f.degree()>0]
    h=(X-l)*(X-r)
    for f in fs: h*=f
    h=h.sqf_part()
    roots=[ab for ab,_ in h.intervals(inf=l,sup=r,eps=Q(1,10**9))]
    assert roots[0]==(l,l) and roots[-1]==(r,r)
    for a,b in zip(roots,roots[1:]):
        left,right=a,b
        while left[1]>=right[0]:
            if left[0]!=left[1]:
                left=h.refine_root(*left,steps=4)
            if right[0]!=right[1]:
                right=h.refine_root(*right,steps=4)
        sample=(left[1]+right[0])/2
        if all(f.eval(sample)>0 for f in fs): return True
    return False

# Small k: first eliminate (k,c2) without guessing an intersection array.
# For fixed t, L increases with p, while the upper bound on s decreases.
P0=P(p0)
survivors=[]
for k in range(9,K):
    delta=Q(1,k)
    for c2 in range(1,(k-1)//8+1):
        s=Q(c2,k)
        amax=k//3+c2-2
        Lmax=Q(amax+1,k)
        fs=[Lmax*(P0-X)-P0**2+X+delta*(1-P0),
            X*(1-P0)*(X+delta)-s*(P0-X)**2]
        if possible(fs,s,Q(1,8)):
            survivors.append((k,c2,amax))
print("Remaining (k,c2) before shell 3:",len(survivors),
      [(k,c) for k,c,_ in survivors],flush=True)

# Now x denotes p. The shell-1 recurrence fixes t as a quadratic in p.
# At d=8, u4=0. Using c3>=c2 and a3>=a1+1-c3 in shell 3 gives
# u3 >= s*t/(p-L+s), as p-L=(1-p)(t+delta)/(p-t)>0.
# Shell 2 gives pt >= sp+(L-s)t+(1-L)u3. Relax the last positive
# term by 1/1000 so every tested inequality is strict, including at ties.
left=[]
trials=0
for k,c2,amax in survivors:
    s=Q(c2,k)
    for a1 in range(amax+1):
        L=Q(a1+1,k)
        tpoly=(X**2*k-X*a1-1).mul_ground(Q(1,k-a1-1))
        fs=[tpoly-s,Q(1,8)-tpoly,36*X-13-49*tpoly,
            X-L,
            (X-L+s)*(X*tpoly-s*X-(L-s)*tpoly)
            -Q(999,1000)*(1-L)*s*tpoly]
        trials+=1
        if possible(fs,Q(13,36),S.Integer(1)):
            left.append((k,a1,c2))
print("Exact (k,a1,c2) checks:",trials,"still possible:",left,flush=True)

# Complementary case, no local independent triple: the local complement
# is triangle-free, regular of degree b1. Any local nonedge gives
# 2(a1+1)<=k+c2-1, hence b1/k>(1-1/8)/2. A shortest odd cycle
# in the local complement would have length h>=5 and h*b1<=2k.
assert Q(7,16)>Q(2,5)
# Thus each local complement is bipartite with equal sides. Its two sides
# are k/2-cliques in the local graph; any mixed clique has size at most
# 2*(k/2-b1)<k/2. The resulting cliques of size k/2+1 cover each edge
# once and each vertex twice. For their incidence matrix N, A+2I=NN^T.
# Here k>8 is even, so the multiplicity of -2 is greater than |V|/2,
# impossible since A8 is a fixed-point-free involution polynomial in A.
assert Q(2,10//2+1)<Q(1,2)
print("Triangle-free local-complement branch excluded for every k.")
print("Diameter-eight antipodal double-cover filter:",
      "complete exclusion" if not left else "only the printed integer triples need further tests")
```
