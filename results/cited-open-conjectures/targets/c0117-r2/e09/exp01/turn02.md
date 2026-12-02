```python
import tempfile, pathlib, os
work = pathlib.Path(tempfile.mkdtemp(prefix="gessel-band-", dir=".")).resolve()
print("work directory:", work, flush=True)
src = r'''
import ctypes as C, ctypes.util, math, sys, time, pickle, os
from collections import Counter
from pathlib import Path

N, K, lo = 1634, 68, 128
L = N+K
Q = (math.factorial(N).bit_length() + 2*L.bit_length() + 2*K + 7)//8*8
mask = (1<<Q)-1
slot = ((2*Q+L.bit_length()+63)//64)*8
lib = C.CDLL(ctypes.util.find_library("gmp"))
mul = getattr(lib,"__gmpn_mul")
sqr = getattr(lib,"__gmpn_sqr")
mul.argtypes = [C.c_void_p,C.c_void_p,C.c_long,C.c_void_p,C.c_long]
mul.restype = C.c_ulong
sqr.argtypes = [C.c_void_p,C.c_void_p,C.c_long]
sqr.restype = None
assert sys.byteorder=="little" and C.sizeof(C.c_ulong)==8

def product(a,b,start,end):
    if start==end:
        return []
    if len(a)<len(b):
        a,b=b,a
    assert a and b and end<=len(a)+len(b)-1
    aa = b"".join(x.to_bytes(slot,"little") for x in a)
    out = C.create_string_buffer((len(a)+len(b))*slot)
    if a is b:
        sqr(out,aa,len(aa)//8)
    else:
        bb = b"".join(x.to_bytes(slot,"little") for x in b)
        mul(out,aa,len(aa)//8,bb,len(bb)//8)
    addr = C.addressof(out)
    return [int.from_bytes(C.string_at(addr+i*slot,Q//8),"little")
            for i in range(start,end)]

def inverse(a,n):
    r = [1]
    while len(r)<n:
        m=len(r)
        h=min(m,n-m)
        err=product(a[:m+h],r,m,m+h)
        r += [(-v)&mask for v in product(r[:h],err,0,h)]
    return r

def nextcol(k,old,cur):
    n=L-k+1
    deriv=[((i+1)*v)&mask for i,v in enumerate(cur[1:n+1])]
    weighted=[((i+1)*v)&mask for i,v in enumerate(deriv)]
    u=product(cur[:n],weighted,0,n)
    t=deriv[:-1]
    v=[0]+product(t,t,0,n-1)
    assert all((a-b)%4==0 for a,b in zip(u,v))
    rhs=[((a-b)&mask)>>2 for a,b in zip(u,v)]
    return rhs if k==2 else product(rhs,inverse(old,n),0,n)

def initial():
    odd=[1]+[i//(i&-i) for i in range(1,L+1)]
    f=1
    for v in odd:
        f=f*v&mask
    g=pow(f*f,-1,1<<Q)
    cur=[0]*(L+1)
    for s in range(L,-1,-1):
        cur[s]=(g<<(2*s.bit_count()))&mask
        g=g*odd[s]**2&mask
    assert cur[:4]==[1,4,4,(pow(9,-1,1<<Q)*16)&mask]
    return 1,[1],cur,[[0]*(N+1),[0]+[1]*N]

def targets():
    ts=set()
    for k in range(21,33):
        m=4*k*k//3
        for n,c in [(m+g,2*k+1) for g in (0,1,2)]+[
            (4*(k+t)**2//3,2*k+t) for t in (1,3)]:
            for d in range(c-2,c+3):
                if n<=601 and d<=42:
                    continue
                ts.add((m,n,d))
    return sorted(ts)

def report(cols):
    W=len(cols)-1
    hi=N-1
    stats={t:Counter() for t in ("size","width","odds")}
    weakest={}
    bad=[]
    def cmp(t,s,k,a,b):
        sign=(a>b)-(a<b)
        stats[t][sign]+=1
        if sign<0:
            bad.append((t,s,k))
        if sign>0:
            v=(10**9*(a-b))//b
            if t not in weakest or v<weakest[t][0]:
                weakest[t]=(v,s,k)
    for k in range(1,W+1):
        a,b=cols[k-1],cols[k]
        e=[b[s+1]-a[s] for s in range(N)]
        for s in range(lo,hi):
            cmp("size",s,k,e[s+1]*b[s],e[s]*b[s+1])
        if k<W:
            c=cols[k+1]
            for s in range(lo,hi+1):
                cmp("width",s,k,(c[s+1]-b[s])*b[s],e[s]*c[s])
                if s<hi:
                    cmp("odds",s,k,b[s]*c[s+1],c[s]*b[s+1])
    print("screen (lo,hi,W)",(lo,hi,W),{t:dict(z) for t,z in stats.items()},
          "weakest floor(1e9*(L/R-1)),s,k",weakest,
          "local reversals",len(bad),bad[:8],flush=True)
    tested=Counter()
    for m,n,d in targets():
        if d>W+1:
            continue
        affected=any(m-1<=s<=(n if t=="width" else n-1) and
                     k<=(d-1 if t=="size" else d-2) for t,s,k in bad)
        if not affected:
            tested["screened"]+=1
        else:
            A=sum(cols[i][m-1]*cols[d-i][n+1] for i in range(1,d))
            B=sum(cols[i][m]*cols[d-i][n] for i in range(1,d))
            tested["convolution sign "+str((A>B)-(A<B))]+=1
            if A<B:
                print("COUNTEREXAMPLE (m,n,d,A_hex,B_hex)",m,n,d,hex(A),hex(B),flush=True)
                break
    print("new moving-band targets:",dict(tested),"of",len(targets()),flush=True)

def run(directory,budget=225):
    start=time.monotonic()
    path=Path(directory)/"state.pkl"
    if path.exists():
        with path.open("rb") as f:
            k,old,cur,cols=pickle.load(f)
    else:
        k,old,cur,cols=initial()
    facts=[1]
    for s in range(1,N+1):
        facts.append(facts[-1]*s)
    recmask=[(1<<v.bit_length())-1 for v in facts]
    square=[((f>>(s-s.bit_count()))**2)&recmask[s] for s,f in enumerate(facts)]
    last=time.monotonic()
    while k<K:
        k+=1
        new=nextcol(k,old,cur)
        col=[(((new[s]-cur[s])>>(2*s.bit_count()))*square[s])&recmask[s]
             for s in range(N+1)]
        assert all(0<=v<=facts[s] for s,v in enumerate(col)) and col[k]==1
        cols.append(col)
        assert sum(c[k] for c in cols)==facts[k]
        if k==2:
            assert all(col[s]+1==math.comb(2*s,s)//(s+1) for s in (2,18,601,N))
        if k==8:
            assert [c[8] for c in cols[1:]]==[1,1429,14337,17557,6105,841,49,1]
        old,cur=cur,new
        now=time.monotonic()
        if k%8==0 or k==2:
            print("width",k,"elapsed",round(now-start,1),flush=True)
        if now-last>75 or now-start>budget or k==K:
            with path.with_suffix(".tmp").open("wb") as f:
                pickle.dump((k,old,cur,cols),f,protocol=5)
            os.replace(path.with_suffix(".tmp"),path)
            last=time.monotonic()
        if now-start>budget:
            break
    report(cols)
    print("width completed",k,"time including screen",round(time.monotonic()-start,1),flush=True)
'''
(work/"band.py").write_text(src)
ns = {}
exec(compile(src, str(work/"band.py"), "exec"), ns)
ns["run"](work)
```
