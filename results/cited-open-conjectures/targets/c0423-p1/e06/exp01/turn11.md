```python
from collections import defaultdict
from functools import cache
from itertools import combinations_with_replacement, product
from math import gcd, isqrt

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def add(a,t,b):
    return tuple(x+t*y for x,y in zip(a,b))

def eg(j,k):
    if not k:
        return j,1,0
    g,r,s = eg(k,j%k)
    return g,s,r-j//k*s

@cache
def classes(d):
    out = []
    for A in range(1,isqrt(d//3)+1):
        for B in range(-A,A+1):
            C,r = divmod(d+B*B,4*A)
            if r or C<A or gcd(A,B,C)!=1 or (B<0 and (A==C or B==-A)):
                continue
            out.append((A,B,C))
    return out

@cache
def oddparts(d):
    out = []
    while d%2==0:
        d//=2
    q=3
    while q*q<=d:
        if d%q==0:
            k=0
            while d%q==0:
                d//=q
                k+=1
            out.append((q,k))
        q+=2
    if d>1:
        out.append((d,1))
    return out

def chi(x,q):
    z=pow(x%q,(q-1)//2,q)
    return 0 if not z else (1 if z==1 else -1)

def sig(d,Q):
    A,B,C=Q
    R=tuple(sorted({t for x in range(8) for y in range(8)
                    if (t:=(A*x*x+B*x*y+C*y*y)%8)%2}))
    return R,tuple(chi(A if A%q else C,q) for q,k in oddparts(d))

planes=defaultdict(dict)
for n in combinations_with_replacement(range(23),3):
    i,j,k=n
    N=dot(n,n)
    if N>500 or gcd(*n)!=1 or any((i+s*j+t*k)%5==0 for s,t in product((-1,1),repeat=2)):
        continue
    g,r,s=eg(j,k)
    u,v=(0,k//g,-j//g),(g,-i*r,-i*s)
    if sum(u)%2:
        if sum(v)%2:
            v=add(v,-1,u)
        u=add(u,1,u)
    elif sum(v)%2:
        v=add(v,1,v)
    while True:
        if dot(v,v)<dot(u,u):
            u,v=v,u
        H,B=dot(u,u),dot(u,v)
        if abs(2*B)<=H:
            break
        v=add(v,-((2*B+H)//(2*H)),u)
    if B<0:
        v=tuple(-x for x in v)
    Q=H//2,abs(B),dot(v,v)//2
    d=(1 if all(x%2 for x in n) else 4)*N
    assert 4*Q[0]*Q[2]-Q[1]**2==d
    planes[d].setdefault(Q,(n,u,v))

def generic_rule(h,d,Q):
    A,B,C=Q
    R,_=sig(d,Q)
    r8=tuple(p for p in (1,3,5,7) if h*p%8 in R)
    if not r8 or any(chi(-d,q)!=1 for q in (3,7) if h%q==0 and d%q):
        return
    fixed={5:chi(h,5)}
    if h%3:
        fixed[3]=-chi(h,3)
    if h%7:
        fixed[7]=chi(h,7)
    signs=[]
    for q,k in oddparts(d):
        e=A if A%q else C
        if h%q:
            z=chi(e*h,q)
        elif k==1:
            z=chi(e*(d//q)*(h//q),q)
        else:
            return
        if q in fixed:
            if z!=fixed[q]:
                return
        else:
            signs.append(z*q)
    return ''.join(map(str,r8)),tuple(signs)

print("Each line: d; representative plane normal(s); generic prime-cofactor rules.")
print("r8 string = allowed p mod 8; signed q = required (p/q); h=gcd(m,21).")
totals=[0,0]
for d,available in sorted(planes.items()):
    groups=defaultdict(list)
    for Q in classes(d):
        groups[sig(d,Q)].append(Q)
    for G in groups.values():
        U=sorted({(A,abs(B),C) for A,B,C in G})
        if any(Q not in available for Q in U):
            continue
        tests={h:r for h in (1,3,7,21) if (r:=generic_rule(h,d,U[0]))}
        if not tests:
            continue
        totals[len(G)>1]+=1
        print(d,"*" if len(G)>1 else "",[available[Q][0] for Q in U],tests)
print("active singleton and additional full genera:",totals)

# Is specifying d alone enough to recover the full-genus rule, without
# storing a separate plane basis for each form? Inspect other genera
# actually realized by a good plane at each of these discriminants.
other=[]
for d,available in sorted(planes.items()):
    groups=defaultdict(list)
    for Q in classes(d):
        groups[sig(d,Q)].append(Q)
    active_full=False
    for G in groups.values():
        U={(A,abs(B),C) for A,B,C in G}
        if U<=available.keys() and any(generic_rule(h,d,G[0]) for h in (1,3,7,21)):
            active_full=True
    if active_full and len({sig(d,Q) for Q in available})!=1:
        other.append(d)
print("active discriminants with more than one plane-realized genus:",other)
```
