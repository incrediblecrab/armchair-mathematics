```python
from itertools import product
from functools import lru_cache
from collections import Counter
import ctypes, os, random, shutil, subprocess, tempfile, time
import numpy as np

start = time.monotonic()
def elapsed(): return time.monotonic()-start
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b
def r7(m,k):
    return ((m<<k)|(m>>(7-k)))&127
def rot(w,k):
    return r7(w&127,k) | (r7(w>>7,k)<<7)
def rev(w):
    return sum(((w>>i)&129)<<((-i)%7) for i in range(7))
def text(w):
    return ''.join(str(((w>>i)&1)+((w>>(i+7))&1)) for i in range(7))

# Generate all normalized six-word assignments not certified by the switch.
raw=[sum((0,1,129)[v]<<i for i,v in enumerate(t)) for t in product(range(3),repeat=7)]
W=sorted({min(rot(w,k) for k in range(7)) for w in raw if w})
n=len(W); ix={w:i for i,w in enumerate(W)}
ref=[ix[min(rot(rev(w),k) for k in range(7))] for w in W]
rots=[[rot(w,k) for k in range(7)] for w in W]
U=(1<<n)-1
cover=[0]*16384
for j,R in enumerate(rots):
    for w in set(R):
        q=w
        while True:
            cover[q]|=1<<j
            if not q: break
            q=(q-1)&w
fail=[]
for w in W:
    row=[]
    for R in rots:
        ok=0
        for v in R: ok |= cover[w&~v]
        row.append(U^ok)
    fail.append(row)
B=[[0]*n for _ in W]; bad=[]
for i in range(n):
    for j in range(i,n):
        for k in bits(fail[i][j]&fail[j][i]&-(1<<j)):
            if (fail[k][i]>>j)&1:
                bad.append((i,j,k))
                for x,y,z in ((i,j,k),(i,k,j),(j,k,i)):
                    B[x][y]|=1<<z
                    B[y][x]|=1<<z
assert not any(all(W[i]<128 for i in t) for t in bad)
@lru_cache(None)
def reflected(m):
    return sum(1<<ref[i] for i in bits(m))
pairs=[sum(1<<j for j in range(n) if B[i][j]) for i in range(n)]
rows=[]
for a,b,c in bad:
    aa,bb,cc=ref[a],ref[b],ref[c]
    for d in bits(pairs[aa]&reflected(pairs[bb])):
        for e in bits(B[aa][d]&reflected(pairs[cc])):
            for f in bits(B[bb][ref[d]]&reflected(B[cc][ref[e]])):
                rows.append((a,b,c,d,e,f))
assert len(rows)==356705
print("unresolved necklace tuples",len(rows),"phase triples each",7**3,flush=True)

# A table word on i<j specifies residue_i - residue_j.
E=((0,1),(0,2),(0,3),(1,2),(1,3),(2,3))
def matrix(words,m=4):
    T=[[0]*m for _ in range(m)]
    edges=E if m==4 else ((0,1),(0,2),(1,2))
    for (i,j),w in zip(edges,words): T[j][i],T[i][j]=w,rev(w)
    return T
def path(words,s,m=4):
    T=matrix(words,m)
    n=m*7*s; allv=(1<<n)-1; block=(1<<(7*s))-1
    @lru_cache(None)
    def cross(w,a,t):
        A=r7(w>>7,a)
        M=r7(w&127,a)
        return sum((((1<<s)-1) if A>>b&1 else (1<<t) if M>>b&1 else 0)<<(b*s)
                   for b in range(7))
    adj=[]
    for i,a,t in product(range(m),range(7),range(s)):
        adj.append(sum((block if i==j else cross(T[i][j],a,t))<<(7*s*j) for j in range(m)))
    name=[sum(((1<<min(s,t+2))-1)<<(s*b) for b in range(m*7)) for t in range(s)]
    def dfs(u,avail,k,t):
        q=adj[u]&avail&name[t]
        if k==5: return ((q&-q).bit_length()-1,) if q else None
        avail &= ~adj[u]
        for v in bits(q):
            a=dfs(v,avail,k+1,max(t,v%s))
            if a is not None: return (v,)+a
        return None
    for i in range(m):
        u=i*7*s
        a=dfs(u,allv^(1<<u),1,0)
        if a is not None:
            a=(u,)+a
            assert len(set(a))==6 and all(bool(adj[x]&(1<<y))==(j==i+1)
                       for i,x in enumerate(a) for j,y in enumerate(a) if i<j)
            return tuple((v//(7*s),v//s%7,v%s) for v in a)

def canon(x):
    d={}
    return tuple(d.setdefault(v,len(d)) for v in x)
@lru_cache(None)
def P(s):
    return sorted({canon(t) for t in product(range(min(s,4)),repeat=4)})
@lru_cache(None)
def lookup(s,h):
    groups={}
    for i,t in enumerate(P(s)):
        key=canon(t[:h]+t[h+1:])
        groups[key]=groups.get(key,0)|(1<<i)
    nums=np.arange(1<<len(P(s)),dtype=np.uint32)
    tab=np.zeros(len(nums),dtype=np.uint16)
    for m in groups.values(): tab[(nums&m)!=0]|=m
    return tab
@lru_cache(None)
def terminal(s):
    T=np.zeros((4,4,4,4,7,7,7),dtype=np.uint16)
    for h in range(3):
        m=sum(1<<i for i,t in enumerate(P(s)) if t[h]==t[3])
        for x in range(4):
            q=[slice(None)]*7; q[h]=q[3]=x; q[4+h]=0
            T[tuple(q)]|=m
    return T
def win(words,s):
    T=terminal(s); M=matrix(words)
    full=np.uint16((1<<len(P(s)))-1)
    def pre(X,h):
        X=np.moveaxis(X,h,0)
        Y=lookup(s,h)[X]
        axis=(4,5,6) if h==3 else 4+h
        def shifts(z):
            return [z]+[np.roll(z,(k,k,k) if h==3 else -k,axis=axis) for k in range(1,7)]
        A=shifts(Y); S=shifts(X)
        out=A[0].copy()
        for v in A[1:]: out|=v
        for i in range(4):
            for j in range(4):
                if j==i: continue
                w=M[i][j]
                for d in bits(w>>7): out[i]|=A[d][j]
                for d in bits((w&127)^(w>>7)): out[i]|=S[d][j]
        return np.moveaxis(out,0,h)
    W=T
    for k in range(1,500):
        B=T|(full^pre(full^W,3))
        V=pre(pre(pre(B,2),1),0)
        if np.all(V==full): return True,k
        if np.array_equal(V,W):
            # In a connected graph any starting cop triple can walk to
            # any winning opening. Check the all-coincident opening directly.
            sheetmask=sum(1<<i for i,t in enumerate(P(s)) if t[:3]==(0,0,0))
            won=all((V[0,0,0,j,a,a,a]&sheetmask)==sheetmask
                    for j in range(4) for a in range(7))
            assert not won
            return False,k
        assert np.all((V&W)==W)
        W=V
    raise RuntimeError("no fixed point")
rng=random.Random(631701)
H=Counter(); ex=set()
def evaluate(words):
    w,k=win(words,5)
    g=99 if w else next(t for t in range(1,6) if not win(words,t)[0])
    p=next((t for t in range(1,7) if path(words,t) is not None),99)
    H[g,p]+=1
    if (g,p) not in ex:
        print("sample thresholds g,p",g,p,"words",list(map(text,words)),
              "rounds at 5",k,"P6",path(words,p) if p!=99 else None,flush=True)
        ex.add((g,p))
    if g<p:
        print("CANDIDATE",list(map(text,words)),g,p,"game",win(words,g),
              "P6",path(words,g),flush=True)
        raise SystemExit
def actual(row,ds):
    return tuple(W[x] for x in row[:3])+tuple(rots[x][d] for x,d in zip(row[3:],ds))
for z in range(160):
    if elapsed()>48: break
    row=rows[0] if z==0 else rng.choice(rows)
    ds=(0,0,0) if z==0 else tuple(rng.randrange(7) for _ in range(3))
    evaluate(actual(row,ds))
print("exact sample histogram",sorted(H.items()),"seconds",round(elapsed(),2),flush=True)

# Exhaustive two-sheet exclusion sieve. On three cliques an induced P6
# must be (Lend,Linner,B0,B1,Rinner,Rend). B0 can be (residue 0,sheet 0).
# The optional compiled kernel implements exactly this test for seven phases.
src=r'''
#include <stdint.h>
static unsigned short N[16384][14];
static int rv[16384],rt[16384][7];
static int rot7(int x,int d){return ((x<<d)|(x>>(7-d)))&127;}
void init(void){
 for(int w=0;w<16384;w++){
  int m=w&127,a=w>>7;
  if(a&~m)continue;
  for(int d=0;d<7;d++){
   rv[w]|=((w>>d)&129)<<((7-d)%7);
   rt[w][d]=rot7(m,d)|(rot7(a,d)<<7);
  }
  for(int x=0;x<14;x++)for(int y=0;y<14;y++){
   int d=(7+y/2-x/2)%7;
   if(((x%2==y%2?m:a)>>d)&1)N[w][x]|=1u<<y;
  }
 }
}
static int middle(int bl,int br,int lr){
 const int all=16383;
 for(int y=1;y<14;y++){
  int l0=N[bl][0],l1=N[bl][y],r0=N[br][0],r1=N[br][y];
  int li=l0&~l1,le=all&~(l0|l1),ri=r1&~r0,re=all&~(r0|r1);
  if(!li||!le||!ri||!re)continue;
  for(int q=li;q;q&=q-1){
   int v=__builtin_ctz((unsigned)q), ai=ri&~N[lr][v],ae=re&~N[lr][v];
   if(!ai||!ae)continue;
   for(int t=le;t;t&=t-1){
    int u=__builtin_ctz((unsigned)t);
    if((ai&~N[lr][u])&&(ae&~N[lr][u]))return 1;
   }
  }
 }
 return 0;
}
int freephases(int a,int b,int c){
 int ret=0;
 for(int d=0;d<7;d++){
  int f=rt[c][d];
  if(!middle(rv[a],rv[b],rv[f]) && !middle(a,rv[f],rv[b]) &&
     !middle(b,f,rv[a]))ret|=1<<d;
 }
 return ret;
}
'''
tmp=tempfile.TemporaryDirectory()
cc=shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
native=None
if cc:
    out=os.path.join(tmp.name,"tri.so")
    cp=subprocess.run([cc,"-O3","-shared","-fPIC","-x","c","-","-o",out],
                      input=src,text=True,capture_output=True)
    if cp.returncode==0:
        lib=ctypes.CDLL(out); lib.init(); native=lib.freephases
        native.argtypes=[ctypes.c_int]*3; native.restype=ctypes.c_int
    else: print("kernel compile unavailable:",cp.stderr[:160],flush=True)
@lru_cache(None)
def free(a,b,c):
    if native is not None: return native(W[a],W[b],W[c])
    return sum(1<<k for k in range(7)
               if path((W[a],W[b],rots[c][k]),2,3) is None)
if native is not None:
    for _ in range(80):
        a,b,_,c,_,_=rng.choice(rows)
        k=rng.randrange(7)
        assert bool(free(a,b,c)&(1<<k))==(path((W[a],W[b],rots[c][k]),2,3) is None)
print("triangle kernel",bool(native),flush=True)

surv_tri=surv_full=done=0
survivors=[]
for row in rows:
    if done%256==0 and elapsed()>188: break
    a,b,c,d,e,f=row
    X=free(a,b,d)
    if X:
        Y=free(a,c,e)
        if Y:
            Z=free(b,c,f)
            if Z:
                S=free(d,e,f)
                if S:
                    for x in bits(X):
                        for y in bits(Y):
                            # Translating residue origins at 2 and 3 to
                            # normalize d and e gives phase z+x-y on f.
                            for z in bits(Z&r7(S,(y-x)%7)):
                                surv_tri+=1
                                words=actual(row,(x,y,z))
                                if path(words,2) is None:
                                    surv_full+=1
                                    if len(survivors)<60: survivors.append(words)
    done+=1
print("normalized rows fully screened",done,"/",len(rows),
      "phase tuples screened",343*done,"survive all triangle tests",surv_tri,
      "P6-free at 2",surv_full,"cache",free.cache_info(),"seconds",round(elapsed(),2),flush=True)
for words in survivors:
    if elapsed()>244: break
    evaluate(words)

# Use remaining budget for the actual thresholds on more hard instances,
# not treating failure of the local switch as a robber certificate.
if not survivors:
    for z in range(3600):
        if elapsed()>244: break
        row=rng.choice(rows)
        evaluate(actual(row,tuple(rng.randrange(7) for _ in range(3))))
print("final exact game/path sample histogram",sorted(H.items()),"total",sum(H.values()),
      "seconds",round(elapsed(),2),flush=True)
tmp.cleanup()
```
