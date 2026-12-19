```python
from pathlib import Path
import tempfile
base = Path("/tmp/angular-schett-ngfakboq/experiment.py")
src2 = r'''
from random import Random
from math import factorial
from time import monotonic

@lru_cache(40)
def oneblock(r):
    def luc(k):
        return r*bc(r-k,k)//(r-k)
    out={}
    for h in range((r-1)//2+1):
        for j in range(max(0,r-1-h-r//2),min(r//2,r-1-h)+1):
            k=r-1-h-j
            w=bc(r-1-h,h)*luc(j)*luc(k)
            assert w%r==0
            out[(r-1-2*h,r-2*j,r-2*k)]=w//r
    return out

@lru_cache(90)
def fastF(p):
    if len(p)==1: return oneblock(p[0])
    out=defaultdict(int)
    for abc,w in fastF(p[:-1]).items():
        for xyz,e in extensions(*abc,p[-1]):
            out[xyz]+=w*e
    return dict(out)

def fastrows(p):
    n,b=divmod(sum(p),2)
    P=[[0]*(n-j+1) for j in range(n+1)]
    for (x,y,z),w in fastF(p).items():
        P[x//2][y//2]+=w
    return P

def probe(p,indices=None):
    N=sum(p); n=N//2
    P=fastrows(p)
    if indices is None: indices=range(1,n)
    kk={}
    nanc=0
    for i in indices:
        if i not in kk: kk[i]=angular(P[i])
        if i-1 not in kk: kk[i-1]=angular(P[i-1])
        d=n-i; A,K=kk[i],kk[i-1]
        C=curvature(K,(d+1)%2,N%2)
        m=len(A)-1
        q=taq(A,mul(K,C))
        if q!=-m or (d%2 and K[0]*C[0]>=0):
            assert taq(A,(1,))==m
            if failure(p,i,P,A,K,C): return -1
        nanc+=2*m+d%2
    return nanc

def sample(N):
    rng=Random(17053+N)
    yield (N,)
    yield (1,)*N
    yield (N//2,)+(1,)*(N-N//2)
    yield (N-2,2)
    yield (2,)*(N//2)+(1,)*(N%2)
    for j in range(3):
        q=[]; todo=N
        while todo:
            k=rng.randint(1,min(8,todo))
            q.append(k);todo-=k
        yield tuple(q)

def sample_run():
    start=monotonic()
    for N in (16,17,20,21,24,25,30,31,40,41,50,51,60,61,72,73,84,85):
        cnt=anc=0
        for p in sample(N):
            a=probe(p)
            if a<0: return
            anc+=a;cnt+=1
            if monotonic()-start>200:
                print("partial",N,cnt,"anchors",anc); return
        print("sample N",N,"cases",cnt,"anchors",anc,flush=True)
'''
p2=base.with_name("samples.py")
p2.write_text(src2)
exec(base.read_text())
exec(src2)
assert all(oneblock(r)==F((r,)) for r in range(1,16))
sample_run()
```
