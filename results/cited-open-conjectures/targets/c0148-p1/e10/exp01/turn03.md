```python
from pathlib import Path
src = r'''
from collections import Counter
from functools import cache
from itertools import permutations, product, accumulate
from math import factorial, prod
from time import monotonic

def parts(n, cap):
    if not n:
        yield ()
    for a in range(min(n,cap),0,-1):
        for p in parts(n-a,a):
            yield (a,)+p

def stat(v):
    return sum(i*a for i,a in enumerate(v))

def near(v,R):
    L=len(v)
    top=v+(0,)*R
    out=[]
    def visit(i,h,left,cap,w,deficits):
        if i>=L and not h:
            out.append((R-left,w,deficits))
            return
        if i==len(top):
            return
        z=top[i]+h
        for g in range(max(0,z-cap),min(z-1,left)+1):
            visit(i+1,g,left-g,z-g,w+(z-g,),deficits+(g,))
    visit(0,0,R,v[0],(),())
    return sorted(out)

@cache
def block_perms(defs):
    m=len(defs)+1
    out=[]
    for p in permutations(range(m)):
        h=0
        for i,k in enumerate(p[:-1]):
            h+=k-i
            if h>defs[i]:
                break
        else:
            sign=(-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])
            out.append((sign,tuple((i,k) for i,k in enumerate(p) if i!=k)))
    return out

@cache
def choices(h):
    groups=[]
    i=0
    while i<len(h):
        if h[i]==0:
            i+=1
            continue
        j=i+1
        while j<len(h) and h[j]:
            j+=1
        groups.append([(s,tuple((i+a,i+b) for a,b in p))
                       for s,p in block_perms(h[i:j])])
        i=j
    out=[]
    for pp in product(*groups):
        moved=tuple(ij for _,p in pp for ij in p)
        if moved:
            out.append((prod(s for s,_ in pp),moved))
    return out

def solve(v,d,R=5,keep=None):
    n=sum(v)
    targets=near(v,R)
    # Bound the l1 norm from (13) before cancellations. Permutations
    # in the alternant cannot cross a zero prefix deficit.
    cells=[(j,a-1-j, sum(y>j for y in v[i+1:]))
           for i,a in enumerate(v) for j in range(a)]
    bound=prod(max(d,abs(a+1-d*(l+1))) if j else d for j,a,l in cells)
    bound*=max(factorial(n)//prod(factorial(a) for a in w) for _,w,_ in targets)
    bound*=factorial(R+1)
    bits=8*((bound.bit_length()+2+7)//8)
    base=1<<bits
    # Shift S gives a polynomial by (2.5); (13) proves Laurent integrality.
    S=d*(n+stat(v))
    diag=1
    s0=S
    for j,a,l in cells:
        r=d*(l+1)-a
        assert r>0
        diag*=((1<<(bits*r))-1)//(base-1)
        s0-=r
    mon={v:diag<<(s0*bits)}
    sch={v:mon[v]} if keep is not None else None
    counts=Counter()
    for dist,w,h in targets:
        if not dist:
            continue
        # N=len(w), scale the first Macdonald difference operator by
        # t^{1-N}. E_x=sum_i q^{x_i}t^{-i}, using zero-based indices.
        den_terms=Counter()
        for i,a in enumerate(w):
            b=v[i] if i<len(v) else 0
            if a!=b:
                den_terms[b+d*i]+=1
                den_terms[a+d*i]-=1
        den_terms={k:c for k,c in den_terms.items() if c}
        assert den_terms,(v,w,d)
        vden=min(den_terms)
        den=sum(c<<(bits*(k-vden)) for k,c in den_terms.items())
        rhs=offset=0
        for s,moved in choices(h):
            a=list(w)
            for i,k in moved:
                a[i]+=k-i
            if min(a)<0:
                continue
            key=tuple(sorted((x for x in a if x),reverse=True))
            if key not in mon:
                continue
            z=mon[key]*s
            offset+=z
            ch=Counter()
            for i,k in moved:
                ch[a[i]+d*k]+=1
                ch[w[i]+d*i]-=1
            rhs+=sum((c*z)<<(bits*k) for k,c in ch.items() if c)
        assert not rhs or (rhs & ((1<<(bits*vden))-1))==0
        val,rem=divmod(rhs>>(bits*vden),den)
        assert rem==0,(v,w,d)
        mon[w]=val-offset
        counts[dist,bool(val)]+=1
        if sch is not None:
            sch[w]=val
        u=bits//8
        data=val.to_bytes((val.bit_length()+7)//8,'little') if val>=0 else b''
        if val<0 or max(data[u-1::u],default=0)>=128:
            y=val
            for i in range(S+n*n+1):
                c=y%base
                if c>=base//2: c-=base
                if c<0:
                    raise ValueError(('NEGATIVE C',v,w,d,i-S,c))
                y=(y-c)//base
                if not y: break
            raise AssertionError((v,w,d,val))
    if keep is not None:
        z=sch[keep]
        cs=[]
        while z:
            cs.append(z%base)
            z//=base
        return counts,[(i-S,c) for i,c in enumerate(cs) if c]
    return counts

def run(n,d):
    start=monotonic()
    counts=Counter()
    nv=0
    for v in parts(n,n):
        if len(v)<4 or v[0]<5 or max(a-b for a,b in zip(v,v[1:]+(0,)))>d:
            continue
        counts.update(solve(v,d))
        nv+=1
    print('n,d,reps,zeros by distance,nonzeros by distance,sec:',n,d,nv,
          [counts[i,False] for i in range(1,6)],
          [counts[i,True] for i in range(1,6)],round(monotonic()-start,2),flush=True)
'''
Path('sort_interval_test.py').write_text(src)
exec(src)
small=solve((4,2,1),2,5,(3,2,2))[1]
print('unshifted small benchmark:',small,flush=True)
assert small==list(zip(range(-17,-4),[1,8,32,84,160,232,262,232,160,84,32,8,1]))
for d in (1,2,3):
    run(23,d)
```
