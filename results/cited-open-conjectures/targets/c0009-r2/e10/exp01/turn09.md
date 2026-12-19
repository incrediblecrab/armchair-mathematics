```python
import itertools as it
import math
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from pathlib import Path

import numpy as np

# Generate marked-edge graphs beyond the two-T-type catalogue.
# On Z/(3d-1), blue differences are d,...,2d-1. This core is
# triangle-free and maximal. Red cliques are contained in d consecutive
# classes: relative to one member, the clockwise and anticlockwise
# offsets are <=d-1, and their sum must also be <=d-1.
start = time.monotonic()

def compositions(n, k):
    for cuts in it.combinations(range(1, n), k-1):
        yield tuple(b-a for a, b in zip((0,)+cuts, cuts+(n,)))

def canon(w):
    w = tuple(map(int, w))
    return min(p[i:]+p[:i] for p in (w, w[::-1]) for i in range(len(p)))

jobs = [(2, (6,7,6,7,6))]
for d in range(4, 8):
    s = 3*d-1
    adj = np.array([[d <= (i-j) % s < 2*d for j in range(s)]
                    for i in range(s)], dtype=np.int16)
    assert not np.any((adj @ adj) * adj)
    assert np.all(adj | (adj @ adj > 0))
    sides = np.array(list(compositions(13, d)), dtype=np.int16)
    ts = list(compositions(6, d-1))
    hist, reps = Counter(), {}
    for v in range(d, s//2+1):  # translation/reflection representatives of marked core edges
        A = np.flatnonzero(adj[0])
        B = np.flatnonzero(adj[v])
        T = sorted(set(range(s)) - set(A) - set(B))
        assert not set(A) & set(B) and len(T) == d-1
        for t in ts:
            for a0 in range(0, len(sides), 20):
                a = sides[a0:a0+20]
                w = np.empty((len(a)*len(sides), s), dtype=np.int16)
                w[:, A] = np.repeat(a, len(sides), axis=0)
                w[:, B] = np.tile(sides, (len(a), 1))
                w[:, T] = t
                # Column j is the weight of the d-class window starting at j.
                z = np.pad(np.cumsum(np.hstack((w, w[:, :d-1])), axis=1,
                                     dtype=np.int16), ((0,0),(1,0)))
                window = z[:, d:] - z[:, :-d]
                good = window.max(1) <= 13
                if not good.any():
                    continue
                ww = w[good]
                deg = np.roll(window[good], -d, axis=1)
                assert np.all(deg[:, 0] == 13) and np.all(deg[:, v] == 13)
                ee = (ww*deg).sum(1)//2
                for e in np.unique(ee[ee >= 190]):
                    ix = np.flatnonzero(ee == e)
                    hist[int(e)] += len(ix)
                    # Keep one representative at each density, favoring a
                    # large twin class. Counts above are marked assignments.
                    sq = (ww[ix]*ww[ix]).sum(1)
                    i = ix[int(sq.argmax())]
                    key = (int(sq.max()), tuple(map(int, ww[i])))
                    if e not in reps or key > reps[e]:
                        reps[e] = key
    print("d", d, "T full-neighborhood types", d-1,
          "marked assignments by blue-edge count", sorted(hist.items()), flush=True)
    for e in sorted(reps, reverse=True):
        jobs.append((d, canon(reps[e][1])))

# Search orders, not just permutations of consecutive classes. The score
# is the sum of all excess interval ranks in both orientations. A zero
# is necessary and sufficient; a positive heuristic minimum is NOT a
# nonexistence certificate.
src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <numeric>
#include <random>
using B=unsigned char;
using V=B __attribute__((vector_size(32)));
using W=std::array<B,64>;
using Clock=std::chrono::steady_clock;
static const V ix={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,
                   17,18,19,20,21,22,23,24,25,26,27,28,29,30,31};
static int d,s,n,w[22];
static inline V load(const B*p){V v;std::memcpy(&v,p,32);return v;}
static inline int cost(const W&p){
    V u=load(p.data()),l=(u^u)+1,r=l,cl=u^u,cr=cl;
    for(int k=1;k<n;k++){
        V v=load(p.data()+k),z=(u>v)?u-v:v-u;
        V red=(z<(B)d)|(z>=(B)(2*d));
        V y=__builtin_shufflevector(l,l,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,
                                        17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0);
        V a=(r+1)&red,b=(y+1)&red;
        l=(y>a)?y:a;r=(r>b)?r:b;
        if(k>=13){
            V on=ix<(B)(n-k);
            cl+=((l-13)&(l>13)&on);
            cr+=((r-13)&(r>13)&on);
        }
    }
    int t=0;for(int i=0;i<n;i++)t+=cl[i]+cr[i];return t;
}
static std::mt19937 rng;
static int pick(int a){return int(rng()%a);}
static void move(W&p){
    int i=pick(n),j=pick(n);if(i>j)std::swap(i,j);
    switch(pick(7)){
    case 0:case 1:std::swap(p[i],p[j]);break;
    case 2:std::reverse(p.begin()+i,p.begin()+j+1);break;
    case 3:std::rotate(p.begin()+i,p.begin()+j,p.begin()+j+1);break;
    case 4:std::rotate(p.begin()+i,p.begin()+i+1,p.begin()+j+1);break;
    default:{
        int k=pick(n+1);if(k>=i&&k<=j+1)break;
        if(k<i)std::rotate(p.begin()+k,p.begin()+i,p.begin()+j+1);
        else std::rotate(p.begin()+i,p.begin()+j+1,p.begin()+k);
    }}
}
int main(){
    int ms;unsigned seed;
    while(scanf("%d%d%u",&d,&ms,&seed)==3){
        s=3*d-1;n=0;
        for(int i=0;i<s;i++){if(scanf("%d",w+i)!=1)return 2;n+=w[i];}
        W base{},best{};
        int pos=0,bc=99999;
        for(int i=0;i<s;i++)for(int j=0;j<w[i];j++)base[pos++]=i;
        rng.seed(seed);
        auto end=Clock::now()+std::chrono::milliseconds(ms);
        unsigned long long trials=0;
        double accept[241];int restart=0;
        do{
            W p=base;
            if(restart && restart%3){p=best;for(int j=0;j<2+restart%9;j++)move(p);}
            else if(restart && restart%2)std::shuffle(p.begin(),p.begin()+n,rng);
            else if(restart){
                int perm[22];std::iota(perm,perm+s,0);std::shuffle(perm,perm+s,rng);
                pos=0;for(int j=0;j<s;j++)for(int k=0;k<w[perm[j]];k++)p[pos++]=perm[j];
            }
            int c=cost(p);
            if(c<bc){bc=c;best=p;}
            for(int epoch=0;epoch<20&&bc;epoch++){
                double T=(restart%4==0?12.0:4.0)*std::pow(0.82,epoch);
                for(int j=0;j<=240;j++)accept[j]=std::exp(-j/T)*4294967296.0;
                for(int j=0;j<1200&&bc;j++){
                    W q=p;move(q);int v=cost(q);trials++;
                    if(v<bc){bc=v;best=q;}
                    if(v<=c||(v-c<=240&&rng()<accept[v-c])){p=q;c=v;}
                }
                if(Clock::now()>=end)break;
            }
            restart++;
        }while(bc&&Clock::now()<end);
        printf("%d %llu ",bc,trials);
        for(int i=0;i<n;i++)printf("%c","0123456789abcdefghijk"[best[i]]);
        puts("");fflush(stdout);
    }
}
"""

def exact(p, d):
    n = len(p)
    blue = {(i,j) for i,j in it.combinations(range(n),2)
            if d <= abs(p[i]-p[j]) < 2*d}
    L, R, lc, rc = {}, {}, {}, {}
    for gap in range(n):
        for i in range(n-gap):
            j = i+gap
            if gap == 0:
                L[i,j] = R[i,j] = 1
                lc[i,j] = rc[i,j] = [0,1]+[0]*13
                continue
            x, y = R[i,j-1], L[i+1,j]
            l, r = lc[i+1,j], rc[i,j-1]
            if (i,j) in blue:
                L[i,j], R[i,j] = y,x
                lc[i,j], rc[i,j] = l,r
            else:
                L[i,j], R[i,j] = max(y,x+1),max(x,y+1)
                lc[i,j] = [0]+[l[k]+r[k-1] for k in range(1,15)]
                rc[i,j] = [0]+[r[k]+l[k-1] for k in range(1,15)]
    ranks = max(L.values()),max(R.values())
    hits = sum(lc[0,j][14] for j in range(n)),sum(rc[i,n-1][14] for i in range(n))
    score = sum(max(0,k-13) for q in (L,R) for k in q.values())
    return ranks,hits,score,blue

def certificate(p, d, label):
    ranks,hits,c,blue = exact(p,d)
    n = len(p)
    tris = sum((i,j) in blue and (i,k) in blue and (j,k) in blue
               for i,j,k in it.combinations(range(n),3))
    mask = sum(1<<j for j,e in enumerate(it.combinations(range(n),2)) if e in blue)
    print(label, "n",n,"d",d,"word",p,"mask",hex(mask),"blue edges",len(blue),
          "blue triangles",tris,"/",math.comb(n,3),"max ranks",ranks,
          "red 14-subsets by orientation",hits,flush=True)
    assert not tris and not c and hits==(0,0)

print("planned full-graph order searches",len(jobs),"generation seconds",
      round(time.monotonic()-start,1),flush=True)
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"walk.cpp").write_text(src)
    exe=str(path/"walk")
    subprocess.run([shutil.which("clang++") or shutil.which("g++"),"-O3","-march=native",
                    "-std=c++17",str(path/"walk.cpp"),"-o",exe],check=True)
    proc=subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    def run(d,w,ms,seed):
        proc.stdin.write(" ".join(map(str,(d,ms,seed,*w)))+"\n");proc.stdin.flush()
        score,trials,word=proc.stdout.readline().split()
        p=tuple(int(x,36) for x in word)
        assert tuple(p.count(i) for i in range(len(w)))==tuple(w)
        ranks,hits,c,blue=exact(p,d)
        assert c==int(score)
        return p,ranks,hits,c,len(blue),int(trials)

    # Work round-robin across numbers of distinct T types.
    jobs.sort(key=lambda t:(-sum(t[1][i]*t[1][j]
                                for i,j in it.combinations(range(len(t[1])),2)
                                if t[0]<=j-i<2*t[0]),t[0],t[1]))
    grouped={d:[j for j in jobs if j[0]==d] for d in (2,4,5,6,7)}
    todo=[z for row in it.zip_longest(*grouped.values()) for z in row if z is not None]
    best=None; best5=None; hit=False; lower=False
    for j,(d,w) in enumerate(todo):
        remaining=253-(time.monotonic()-start)
        if remaining<1:break
        ms=int(1000*min(remaining,12 if d==2 else max(1,min(6,remaining/(len(todo)-j+1)))))
        p,ranks,hits,c,e,trials=run(d,w,ms,20261203+j)
        print("d",d,"weights",w,"blue",e,"ranks",ranks,"red 14-hits",hits,
              "score",c,"orders sampled",trials,flush=True)
        if d==2:best5=(p,ranks,hits)
        key=(max(ranks),sum(hits),c)
        if best is None or key<best[0]:best=(key,d,p)
        if not c:
            certificate(p,d,"COUNTEREXAMPLE")
            hit=True;break
        # Diagnostic on this very order: does removing a single vertex
        # destroy every red 14-traversal? This is only a K31 lower bound.
        if not lower and max(ranks)<=15:
            for i in range(32):
                q=p[:i]+p[i+1:]
                if exact(q,d)[2]==0:
                    certificate(q,d,"ONE-DELETION NEAR MISS (not a counterexample)")
                    lower=True;break
    if not hit and best:
        print("closest full order by (maximum rank, total 14-hits, excess score):",best,flush=True)
    if best5:print("C5 best explicit order and ranks/hits:",best5,flush=True)
    proc.stdin.close();assert proc.wait()==0
```
