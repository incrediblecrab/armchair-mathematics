```python
import tempfile, pathlib, time
work = pathlib.Path(tempfile.mkdtemp(prefix="f12_"))
src = r'''
from functools import cache
from itertools import permutations, product
from collections import Counter
from math import comb, factorial

def parts(n):
    if not n:
        yield ()
        return
    for v in parts(n-1):
        for k in range(max(v,default=-1)+2):
            yield v+(k,)

@cache
def canon(n,A,B,E):
    return min((n, sum(1<<p[i] for i in range(n) if A>>i&1),
                sum(1<<p[i] for i in range(n) if B>>i&1),
                tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in E)))
               for p in permutations(range(n)))

start=canon(4,3,12,((0,2),(0,3),(1,2),(1,3)))
def subsets(v):
    return [s for s in range(v+1) if s&v==s]

@cache
def kernel(core):
    n,A,B,E=core
    out=Counter()
    for v in parts(n):
        m=max(v)+1
        groups=[{i for i in range(n) if v[i]==k} for k in range(m)]
        NA={i for i in range(n) if A>>i&1}
        NB={i for i in range(n) if B>>i&1}
        aa=sum(1<<k for k,g in enumerate(groups) if g&NA)
        bb=sum(1<<k for k,g in enumerate(groups) if g&NB)
        for pa,pb,pc in product(subsets(aa),subsets(bb),range(1<<m)):
            ed=set(E)
            for k,g in enumerate(groups):
                # Eliminate attached vertices, retaining all connections they induce
                # inside their block. Attachments are also incident to other blocks.
                for flag,N in ((pa,NA),(pb,NB),(pc,set(range(n)))):
                    if flag>>k&1:
                        h=sorted(g&N)
                        ed.update((h[0],j) for j in h[1:])
            valid=True
            for g in groups:
                seen={min(g)}
                while True:
                    t=seen|{j for i,j in ed if i in seen and j in g}|{i for i,j in ed if j in seen and i in g}
                    if t==seen: break
                    seen=t
                if seen!=g:
                    valid=False
                    break
            if not valid: continue
            qq={tuple(sorted((v[i],v[j]))) for i,j in E if v[i]!=v[j]}
            for s,t in ((pa,aa),(pb,bb),(pc,(1<<m)-1)):
                qq.update(tuple(sorted((k,l))) for k in range(m) if s>>k&1
                          for l in range(m) if l!=k and t>>l&1)
            key=canon(m,aa,bb,tuple(sorted(qq)))
            out[key,pa.bit_count(),pb.bit_count(),pc.bit_count()]+=1
    return out

@cache
def st(n,k):
    if n==0: return int(k==0)
    if k<=0 or k>n: return 0
    return st(n-1,k-1)+k*st(n-1,k)
@cache
def axis(n,p,cl):
    if cl:
        return [(i,st(n,i+p)*factorial(i+p)//factorial(i)) for i in range(n-p+1)
                if st(n,i+p)]
    return [(i,comb(n,i)*factorial(p)*st(n-i,p)) for i in range(n-p+1) if st(n-i,p)]

W=96
base=1<<(8*W)
@cache
def bias(n): return (base//2)*((base**n-1)//(base-1))
def unpack(t,n):
    buf=(t+bias(n)).to_bytes(n*W,'little')
    return [int.from_bytes(buf[i:i+W],'little')-base//2 for i in range(0,len(buf),W)]
def pack(h):
    return int.from_bytes(b''.join(t.to_bytes(W,'little') for t in h),'little')
@cache
def H(core,a,b,c):
    r=core[0]+a+b+c-1
    if not r: return 1
    T=0
    for (q,p,s,t),mult in kernel(core).items():
        if p>a or s>b or t>c: continue
        sub=0
        for i,wi in axis(a,p,False):
            for j,wj in axis(b,s,False):
                z=0
                for k,wk in axis(c,t,True):
                    if core==q and (a,b,c)==(i,j,k): continue
                    z+=wk*H(q,i,j,k)
                sub+=wi*wj*z
        T+=mult*sub
    # H returns (-1)^rank H*(base).  The top term is included in T.
    u=unpack(T,r+1)
    h=[]
    d=0
    for i in range(r):
        d+=u[r-i]-u[i]
        h.append(d if r%2==0 else -d)
    assert h==h[::-1] and min(h)>0
    return pack(h)*(-1)**r

def coeff(a,b,c):
    r=3+a+b+c
    return unpack((-1)**r*H(start,a,b,c),r)

def ev(h,p,q):
    # sign of H(-p/q), for q a power of two
    s=h[-1]; shift=q.bit_length()-1
    for i,v in enumerate(reversed(h[:-1]),1):
        s=-p*s+(v<<(shift*i))
    return (s>0)-(s<0)
def certify(h):
    assert h==h[::-1] and len(h)==74 and sum((-1)**i*v for i,v in enumerate(h))==0
    # Find disjoint sign-change intervals strictly within (-1,0).
    # At -1 itself H vanishes, so use H/(1+x).
    g=[]
    for v in h[:-1]: g.append(v-(g[-1] if g else 0))
    assert g[-1]==h[-1] and g==g[::-1]
    prev=ev(g,1,1); num=0; brackets=[]; last=(1,1)
    for k in range(128):
        q=32<<k
        for p in range(31,15,-1):
            s=ev(g,p,q)
            if s:
                if s!=prev:
                    brackets.append((last,(p,q))); num+=1
                last=(p,q); prev=s
        if num==36: break
    return num,brackets
'''
(work/'engine.py').write_text(src)
print("WORK",str(work),flush=True)
exec(compile(src,'engine.py','exec'))
print("C4 check:",coeff(0,0,0),flush=True)
seen={start}; todo=[start]
while todo:
    for q,*_ in kernel(todo.pop()):
        if q not in seen: seen.add(q);todo.append(q)
print("core types, total kernel terms:",len(seen),sum(len(kernel(q)) for q in seen),flush=True)
for a,b,c in [(1,69,1),(1,1,69)]:
    clock=time.monotonic()
    h=coeff(a,b,c)
    n,br=certify(h)
    print((a,b,c),"degree",len(h)-1,"constant",h[0],"sign changes in (-1,0)",n,
          "outermost brackets",br[:1]+br[-1:],"seconds",round(time.monotonic()-clock,2),flush=True)
    (work/f'h_{a}_{b}_{c}.txt').write_text(repr(h))
```
