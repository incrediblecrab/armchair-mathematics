```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
import sympy as S

# B omits b_m=0; C includes c_0=0.
bases = {}
def add(name, B, C):
    B, C = tuple(B), tuple(C)
    assert len(C) == len(B)+1 and C[:2] == (0,1)
    assert all(B[0]-b-c >= 0 for b,c in zip(B+(0,),C))
    bases.setdefault((B,C),name)

def fold(name,B,C):
    D = len(B)
    m = D//2
    add(name,B[:m],list(C[:m])+[C[m]*(2 if D%2==0 else 1)])

for m in (4,5,6):
    for q in range(2,17):
        add(f"H({m},{q})",[(m-i)*(q-1) for i in range(m)],range(m+1))
    for n in range(2*m,2*m+17):
        add(f"J({n},{m})",[(m-i)*(n-m-i) for i in range(m)],
            [i*i for i in range(m+1)])
    for n in (2*m,2*m+1):
        add(f"half Q{n}",[(n-2*i)*(n-2*i-1)//2 for i in range(m)],
            [i*(2*i-1) for i in range(m+1)])
    for D in (2*m,2*m+1):
        fold(f"fold Q{D}",list(range(D,0,-1)),list(range(D+1)))
        fold(f"fold J({2*D},{D})",[(D-i)**2 for i in range(D)],
             [i*i for i in range(D+1)])
        fold(f"fold half Q{2*D}",[(D-i)*(2*(D-i)-1) for i in range(D)],
             [i*(2*i-1) for i in range(D+1)])
    add(f"Odd({m+1})",[m+1-(i+1)//2 for i in range(m)],
        [(i+1)//2 for i in range(m+1)])
    for n in (2*m,2*m+1):
        add(f"cycle {n}",[2]+[1]*(m-1),[0]+[1]*(m-1)+[2 if n%2==0 else 1])

for q in (2,3,4,5,7,8,9,11,13,16,19,23,27,32,49,64):
    # Flags of W(3,q) and of the split Cayley hexagon H(q).
    for m in (4,6):
        add(f"flags m={m} q={q}",[2*q]+[q]*(m-1),[0]+[1]*(m-1)+[2])
for q in (2,8):
    for s,t in ((q,q*q),(q*q,q)):
        add(f"octagon points ({s},{t})",[s*(t+1)]+[s*t]*3,[0,1,1,1,t+1])
add("dodecahedron",[3,2,1,1,1],[0,1,1,1,2,3])
add("Coxeter",[3,2,2,1],[0,1,1,1,2])

def tri(b,c):
    return ([b[0]-y-z for y,z in zip(b,c)],
            [b[i-1]*c[i] for i in range(1,len(c))])

def minors(T,h,D):
    # p_i = D^i det((h/D)I - leading i by i block).
    a,e = T
    p = [1,h-D*a[0]]
    dd = D*D
    for v,w in zip(a[1:],e):
        p.append((h-D*v)*p[-1]-dd*w*p[-2])
    return p

def above(p):
    s = [v>0 for v in p if v]
    return sum(a!=b for a,b in zip(s,s[1:]))

x = S.symbols("x")
X = S.Poly(x,x,domain=S.ZZ)
one = X**0
def cp(T):
    a,e = T
    f,g = one,X-a[0]
    for v,w in zip(a[1:],e):
        f,g = g,(X-v)*g-w*f
    return g

def multiplicities(T,N):
    a,e = T
    f,g = cp(T),cp((a[1:],e[1:]))
    df = f.diff()
    out = []
    for h,power in f.factor_list()[1]:
        assert power==1
        den,num = df.rem(h),(N*g).rem(h)
        v = Q(int(num.LC()),int(den.LC()))
        if v.denominator!=1 or v<=0 or num!=int(v)*den:
            return None
        out.append((str(h.as_expr()),int(v)))
    assert sum(S.degree(S.sympify(h),x)*v for h,v in out)==N
    return out

def signs_for(T,H,B,C,d,r,t):
    m=len(B)
    J=(d-1)//2
    pref=[1]
    for b in B:
        pref.append(pref[-1]*b)
    for bits in (32,72,160):
        D=1<<bits
        lo,hi=-B[0]*D-1,B[0]*D
        while hi-lo>1:
            z=(lo+hi)//2
            if above(minors(H,z,D)):
                lo=z
            else:
                hi=z
        ph=minors(H,hi,D)
        exact=ph[-1]==0
        # The isolated near-block root must be the full shell matrix's
        # second largest, including in the rational-root case.
        if above(minors(T,hi,D))!=1 or above(minors(T,lo,D))!=2:
            continue
        if exact:
            lo=hi
        pl=minors(H,lo,D)
        if min(pl[:J+1])<=0:
            continue
        # Each leading determinant through degree J is increasing here:
        # its roots lie strictly to the left (positive leading minors).
        L=[Q(pl[j],D**j*pref[j]) for j in range(J+1)]
        U=[Q(ph[j],D**j*pref[j]) for j in range(J+1)]
        signs=[]
        for j in range(2,J+1):
            pair=[]
            for e in (1,0):  # compare R_(d-j) with R_(d-e)
                low=(d-j)**2*(r-1+L[e])-(d-e)**2*(r-1+U[j])
                high=(d-j)**2*(r-1+U[e])-(d-e)**2*(r-1+L[j])
                pair.append(1 if low>0 else -1 if high<0 else 0 if low==high==0 else None)
            signs.append(tuple(pair))
        if all(None not in pair for pair in signs):
            return signs,(Q(lo,D),Q(hi,D))
    # Algebraic equality at a non-dyadic root is possible.
    root=cp(H).real_roots(radicals=False)[-1]
    u=[S.Integer(1),root/B[0]]
    for j in range(1,J):
        u.append(((root-(B[0]-B[j]-C[j]))*u[-1]-C[j]*u[-2])/B[j])
    signs=[tuple(int(S.sign((d-j)**2*(r-1+u[e])-(d-e)**2*(r-1+u[j])))
                 for e in (1,0)) for j in range(2,J+1)]
    assert above(minors(T,hi,D))==1 and above(minors(T,hi-1,D))==2
    return signs,(Q(hi-1,D),Q(hi,D))

counts=defaultdict(Counter)
examples={}
survivors=[]
for (B,C),name in bases.items():
    m=len(B)
    ba,be=tri(B+(0,),C)
    for odd in (0,1):
        d=2*m+odd
        if d<=8: continue
        for r in (2,3):
            # For larger r (and some r=3), even u_j>0 suffices:
            # r(d-2)^2 <= (r-1)d^2 rules out every interior winner.
            if r*(d-2)**2<=(r-1)*d*d: continue
            if odd:
                ts=range(C[-1],1+min(ba[-1],B[-1])//(r-1))
            else:
                ts=() if C[-1]%r else (C[-1]//r,)
            for t in ts:
                b=B+((r-1)*t,)+(C[::-1] if odd else C[-2::-1])
                c=(C+(t,) if odd else C[:-1]+(t,))+B[::-1]
                if any(v<w for v,w in zip(b,b[1:])) or any(v>w for v,w in zip(c,c[1:])):
                    continue
                T=tri(b,c)
                if min(T[0])<0 or (d<=12 and not any(T[0])): continue
                layers=[1]
                for i in range(1,d+1):
                    n,rem=divmod(layers[-1]*b[i-1],c[i])
                    assert rem==0
                    layers.append(n)
                assert layers[-1]==r-1
                H=(ba[:-1]+[ba[-1]-r*t],be) if odd else (ba[:-1],be[:-1])
                sg,interval=signs_for(T,H,B,C,d,r,t)
                cnt=counts[d,r]
                cnt["screened"]+=1
                cnt["interior distances"]+=len(sg)
                cnt["beat d"]+=sum(v==1 for u,v in sg)
                cnt["beat d-1"]+=sum(u==1 for u,v in sg)
                wins=[d-j for j,p in enumerate(sg,2) if p==(1,1)]
                if wins:
                    cnt["reversing arrays"]+=1
                    N=sum(layers)
                    mu=multiplicities(T,N)
                    if mu is not None:
                        cnt["integral multiplicities"]+=1
                        survivors.append((name,d,r,t,b,c,N,wins,mu))
                    examples.setdefault((d,r),(name,t,N,wins,tuple(map(str,interval)),sg))
print("Distinct realized fold arrays:",len(bases))
for key in sorted(counts):
    print("(d,r)",key,dict(counts[key]))
for key,ex in sorted(examples.items()):
    print("First formal reversal",key,ex)
print("Reversals passing full multiplicities:",len(survivors))
for row in survivors[:30]:
    print(row)
```
