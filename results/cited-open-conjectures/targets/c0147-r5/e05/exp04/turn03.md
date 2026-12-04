```python
from collections import Counter
import sympy as S

# L=r+2 >= 5, N=2L. A key (i,j) represents U_(iN+j), U_e=1-q^e.
# The complemented shape (L,2,1) loses at most three boxes.
# Encode its subshapes (L-d,b,c) by (d,b,c).
def bump(f, i, j, count):
    f[i,j] += count

def branch(A, B):
    d,b,c = A
    u,s,t = B
    f = Counter()
    cols = set(range(s+1,b+1)) | set(range(t+1,c+1))
    # Columns 1 and 2, where the short rows live.
    for i, changed, width in ((0,d!=u,2), (1,b!=s,s), (2,c!=t,t)):
        if not changed:
            continue
        for j in range(1,width+1):
            if j in cols:
                continue
            for (v,w,x), sign in ((B,1),(A,-1)):
                if i == 0:
                    high, twice_arm, leg = 1, -2*v-2*j, (w>=j)+(x>=j)
                elif i == 1:
                    high, twice_arm, leg = 0, 2*(w-j), int(x>=j)
                else:
                    high, twice_arm, leg = 0, 2*(x-j), 0
                bump(f,high,twice_arm+leg+1,sign)
                bump(f,high,twice_arm+leg+2,-sign)
    # First-row columns >=3: telescope B(m)/B(m+u-d),
    # B(m)=U_(2m+1)/U_(2m+2), 0<=m<=L-u-3.
    for m in range(u-d):
        bump(f,0,2*m+1,1)
        bump(f,0,2*m+2,-1)
        bump(f,1,-2*u-3+2*m,-1)
        bump(f,1,-2*u-2+2*m,1)
    return f

paths = []
for b in (1,2):
    for c in (0,1):
        for s in range(c,b+1):
            for u in range(s+1):
                for d in range(u+1):
                    A,V,H = (0,2,1),(d,b,c),(u,s,0)
                    zdeg = 3+u-s
                    shift = 3+d-b-c+s
                    f = branch(A,V)
                    f.update(branch(V,H))
                    # Divide the principal specialization by E_(L-2),
                    # E_m = product_(j=1)^m U_(2j)/U_(2j-1).
                    off = -u-s
                    sign = 1 if off>-2 else -1
                    for j in range(min(off,-2)+1,max(off,-2)+1):
                        bump(f,1,2*j,sign)
                        bump(f,1,2*j-1,-sign)
                    paths.append((zdeg,shift,f))

q,Y = S.symbols("q Y")
def factor(e):
    i,j = e
    assert i in (0,1) and 10*i+j>=0
    return S.Poly(1-Y**i*q**(10*i+j),q,Y,domain=S.ZZ)

def predicted(a):
    # Return rational monomials for the positive formula before restoring
    # q^(L-1), the common E_(L-2), and the integral cell product.
    ans = []
    if a==2:
        for j,h in ((0,1),(4,1),(1,1),(3,1),(1,2),(3,2),(2,0)):
            f = Counter([(0,2),(1,-h),(1,h)])
            f.subtract([(0,4),(1,-2),(1,1)])
            ans.append((1+j,f))
    else:
        f=Counter([(0,2),(1,-1),(1,2)])
        f.subtract([(0,1),(1,-2),(1,1)])
        ans.append((1,f))
    return ans

for a in (2,3):
    summands = [(1 if b==a else -1,s,f)
                for b,s,f in paths if b in (a-1,a)]
    number = len(summands)
    summands.extend((-1,s,f) for s,f in predicted(a))
    keys = sorted(set().union(*(set(f) for _,_,f in summands)))
    common = {e:min(f.get(e,0) for _,_,f in summands) for e in keys}
    total = S.Poly(0,q,Y,domain=S.ZZ)
    for sign,shift,f in summands:
        p = S.Poly(sign*q**shift,q,Y,domain=S.ZZ)
        for e in keys:
            m = f.get(e,0)-common[e]
            if m:
                p *= factor(e)**m
        total += p
    print("b =",a,"ungrouped paths =",number,
          "cleared difference in Z[q,Y] =",total.as_expr(),flush=True)
    assert total.is_zero

def brackets(seq):
    v=[1]
    for e in seq:
        w=[0]*(len(v)+e-1)
        z=0
        for i in range(len(w)):
            if i<len(v): z+=v[i]
            if i>=e: z-=v[i-e]
            w[i]=z
        v=w
    return v

for L in range(5,11):
    N=2*L
    K=[2,N+4,*range(7,N+2,2),*range(4,N,2),*range(2,N-2,2)]
    # Independently cancel the actual dual integral hook product times E_(L-2).
    shape=(L+1,L,L-1,1)
    hooks=Counter(2*(w-j)+1+sum(v>=j for v in shape[i+1:])
                  for i,w in enumerate(shape) for j in range(1,w+1))
    hooks.update(range(2,N-2,2))
    hooks.subtract(range(1,N-3,2))
    hooks.subtract([N-2,N+1,4])
    hooks.update([2])
    del hooks[1]
    assert hooks==Counter(K)
    for a in (L+1,L+2):
        data = ([(j,[N-h,N+h]) for j,h in
                 ((0,1),(4,1),(1,1),(3,1),(1,2),(3,2),(2,0))]
                if a==L+1 else [(0,[4,N-1,N+2])])
        p=Counter()
        for j,fac in data:
            for i,v in enumerate(brackets(K+fac)):
                p[L+j+i]+=v
        print("r",L-2,"a",a,"support", (min(p),max(p)),
              "first",p[min(p)],"middle",p[(min(p)+max(p))//2],flush=True)
```
