```python
from itertools import combinations as C
from math import comb
from time import monotonic
from random import Random
import ctypes
import os
import shutil
import subprocess
import tempfile
import numpy as np
from pysat.solvers import Solver

start = monotonic()
rng = Random(4222505)
n = 25
edges = list(C(range(n), 2))
idx = {e:i for i,e in enumerate(edges)}
K = np.array([[idx[e] for e in C(s,2)] for s in C(range(n),5)], dtype=np.int16)
P = np.array([[idx[a,f],idx[b,f],idx[b,e],idx[c,e],idx[c,d]]
              for a,b,c,d,e,f in C(range(n),6)], dtype=np.int16)
K1, P1 = K+1, P+1
print("Unrestricted search: 300 red-edge bits;", len(K), "clique clauses;",
      len(P), "path clauses", flush=True)

def defects(bits):
    return K[np.all(bits[K] == 1, axis=1)], P[np.all(bits[P] == 0, axis=1)]

def certificate(bits):
    red = {e for i,e in enumerate(edges) if bits[i]}
    rc = sum(all(e in red for e in C(s,2)) for s in C(range(n),5))
    bp = sum(not any(e in red for e in ((a,f),(b,f),(b,e),(c,e),(c,d)))
             for a,b,c,d,e,f in C(range(n),6))
    print("CERT25 red-mask (lex pairs low bit first)",
          hex(sum(1<<i for i in range(300) if bits[i])),
          "red edges", len(red), "red K5", rc, "/", comb(25,5),
          "blue AP6", bp, "/", comb(25,6), flush=True)
    assert rc == bp == 0

def lifted(trial):
    if trial % 3 == 0:
        sm = 0x55295ebbc1a0570
        base = {e for t,e in enumerate(C(range(12),2)) if sm>>t&1}
        w = list(range(24))
        w.insert(rng.randrange(25),24)
        def red(a,b):
            if 24 in (a,b):
                return rng.random()<0.66
            if (a<12)!=(b<12):
                return True
            return tuple(sorted((a%12,b%12))) in base
    elif trial % 3 == 1:
        sm = 0xaf575f7bfbbf3abff9abfff73ff852ff56fe9bafa0
        base = {e for t,e in enumerate(C(range(19),2)) if sm>>t&1}
        w = list(range(19))
        for x in rng.sample(w,6):
            w.insert(max(0,min(len(w),w.index(x)+rng.randrange(-3,4))),x)
        def red(a,b):
            return tuple(sorted((a,b))) in base
    else:
        return np.array([rng.random()<0.68 for e in edges], dtype=np.uint8)
    return np.array([red(w[i],w[j]) for i,j in edges], dtype=np.uint8)

# Weighted local search on exactly the original clauses. The native kernel
# maintains true-literal counts, unique satisfiers, and make/break scores.
src = r'''
#include <algorithm>
#include <chrono>
#include <cstring>
#include <random>
#include <vector>
#include <array>
using namespace std;
struct Clause {
    short v[10];
    short w=1, x=0;
    unsigned char l=0, pos=0, cnt=0;
};
static vector<Clause> cs;
static vector<int> inc[300], bad, loc;
static unsigned char bitv[300];
static int mk[300],br[300],agev[300];
static mt19937 gen;
extern "C" void init(const short *a,int na,const short *b,int nb) {
    cs.resize(na+nb); loc.resize(na+nb);
    for(int id=0;id<na+nb;++id) {
        auto &c=cs[id]; c.pos=id>=na; c.l=c.pos?5:10;
        auto p=c.pos?b+5*(id-na):a+10*id;
        for(int j=0;j<c.l;++j) {c.v[j]=p[j];inc[p[j]].push_back(id);}
    }
}
static void reset(const unsigned char *a) {
    memcpy(bitv,a,300); memset(mk,0,sizeof(mk)); memset(br,0,sizeof(br));
    fill(agev,agev+300,-100); bad.clear();
    for(int id=0;id<(int)cs.size();++id) {
        auto &c=cs[id]; c.cnt=c.x=0; c.w=1;
        for(int i=0;i<c.l;++i) {
            int v=c.v[i]; if(bitv[v]==c.pos) {++c.cnt;c.x^=v;}
        }
        if(!c.cnt) {loc[id]=bad.size();bad.push_back(id);
            for(int i=0;i<c.l;++i) ++mk[c.v[i]];
        } else if(c.cnt==1) ++br[c.x];
    }
}
static void flip(int v) {
    bitv[v]^=1;
    for(int id:inc[v]) {
        auto &c=cs[id]; int old=c.x; c.x^=v;
        if(bitv[v]==c.pos) {
            if(c.cnt==0) {
                int q=loc[id]; bad[q]=bad.back();loc[bad[q]]=q;bad.pop_back();
                for(int j=0;j<c.l;++j) mk[c.v[j]]-=c.w;
                br[v]+=c.w;
            } else if(c.cnt==1) br[old]-=c.w;
            ++c.cnt;
        } else {
            --c.cnt;
            if(c.cnt==0) {
                br[v]-=c.w;loc[id]=bad.size();bad.push_back(id);
                for(int j=0;j<c.l;++j) mk[c.v[j]]+=c.w;
            } else if(c.cnt==1) br[c.x]+=c.w;
        }
    }
}
extern "C" int walk(unsigned char *a,int seed,int millis,int *nsteps) {
    gen.seed(seed);reset(a);
    auto end=chrono::steady_clock::now()+chrono::milliseconds(millis);
    int best=bad.size(),last=0,t=0;
    for(;!bad.empty();++t) {
        if(!(t&127) && chrono::steady_clock::now()>=end) break;
        if(t-last>3500) {
            unsigned char copy[300]; memcpy(copy,a,300);
            for(int j=0;j<2+(seed%7);++j) copy[gen()%300]^=1;
            reset(copy); last=t;
        }
        if(bad.empty()) {best=0;memcpy(a,bitv,300);break;}
        int v=-1,bs=0;
        for(int i=0;i<300;++i) if(mk[i]) {
            int score=mk[i]-br[i];
            if(score>0 && (score>bs || (score==bs && (v<0 || agev[i]<agev[v])))) {
                v=i;bs=score;
            }
        }
        if(v<0) {
            for(int id:bad) {
                auto &c=cs[id];
                if(c.w<2000) {++c.w;for(int j=0;j<c.l;++j) ++mk[c.v[j]];}
            }
            auto &c=cs[bad[gen()%bad.size()]];
            if(gen()%100 < 6+(unsigned)seed%12) v=c.v[gen()%c.l];
            else {
                bs=-1000000000;
                for(int j=0;j<c.l;++j) {
                    int i=c.v[j], score=mk[i]-br[i]-(t-agev[i]<=2?5:0);
                    if(score>bs || (score==bs && agev[i]<agev[v])) {v=i;bs=score;}
                }
            }
        }
        agev[v]=t;flip(v);
        if((int)bad.size()<best) {best=bad.size();memcpy(a,bitv,300);last=t;}
    }
    *nsteps=t;return best;
}
'''

tmp = tempfile.TemporaryDirectory()
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
lib = None
if cc:
    out = os.path.join(tmp.name,"walk.so")
    cp = subprocess.run([cc,"-x","c++","-","-O3","-std=c++14","-fPIC","-shared","-o",out],
                        input=src, text=True, capture_output=True)
    if cp.returncode:
        print("Native kernel unavailable:",cp.stderr[:500],flush=True)
    else:
        lib = ctypes.CDLL(out)
        ptr = ctypes.c_void_p
        lib.init.argtypes = [ptr,ctypes.c_int,ptr,ctypes.c_int]
        lib.walk.argtypes = [ptr,ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_int)]
        lib.init(K.ctypes.data,len(K),P.ctypes.data,len(P))

def permute(bits,order):
    return np.array([bits[idx[tuple(sorted((order[i],order[j])))]] for i,j in edges],
                    dtype=np.uint8)

def repair(bits,free,frac,budget,engine):
    allowed = np.array([i in free or j in free or rng.random()<frac for i,j in edges])
    cnf = []
    for arr,sign in ((K1,-1),(P1,1)):
        f = np.r_[False,allowed]
        sat = np.r_[False,(~allowed) & (bits==(1 if sign==1 else 0))]
        sub = arr[~sat[arr].any(axis=1)]
        keep = f[sub]
        width = keep.sum(axis=1)
        if np.any(width==0):
            return None
        for w in range(1,arr.shape[1]+1):
            use = width==w
            if np.any(use):
                rows = (sign*sub[use][keep[use]].reshape(-1,w)).tolist()
                cnf.extend(rows)
    with Solver(name=engine,bootstrap_with=cnf) as s:
        s.set_phases([(i+1)*(1 if bits[i] else -1) for i in range(300) if allowed[i]])
        s.conf_budget(budget)
        if s.solve_limited() is not True:
            return None
        positive = set(s.get_model())
    return np.array([(i+1 in positive) if allowed[i] else bits[i] for i in range(300)],
                    dtype=np.uint8)

def defect_vertices(a,b):
    return [set(v for z in row for v in edges[z]) for arr in (a,b) for row in arr]

def hitsets(parts):
    rem = list(parts)
    hit = []
    while rem:
        scores = [sum(v in s for s in rem) for v in range(25)]
        v = rng.choice([i for i,z in enumerate(scores) if z==max(scores)])
        hit.append(v)
        rem = [s for s in rem if v not in s]
    return hit

def search():
    pool = []
    record = (10**9,None)
    totalsteps = repairs = 0
    for epoch in range(300):
        if monotonic()-start > 278:
            break
        if epoch<3 or epoch%5==1 or not pool:
            bits = lifted(epoch)
        else:
            bits = rng.choice(pool[:8])[2].copy()
            if epoch%2==0:
                order = list(range(25))
                for _ in range(rng.randrange(1,5)):
                    i = rng.randrange(24)
                    order[i],order[i+1] = order[i+1],order[i]
                bits = permute(bits,order)
            for i in rng.sample(range(300),rng.randrange(2,20)):
                bits[i] ^= 1
        if lib:
            steps = ctypes.c_int()
            best = lib.walk(bits.ctypes.data,rng.randrange(1,2**30),3800,ctypes.byref(steps))
            totalsteps += steps.value
        a,b = defects(bits)
        if lib:
            assert best==len(a)+len(b),(best,len(a),len(b))
        if not len(a)+len(b):
            certificate(bits)
            return
        val = len(a)+len(b)
        if val<record[0]:
            record = val,bits.copy()
            print("Best exact defect counts (red K5, blue AP6):",(len(a),len(b)),
                  "epoch",epoch,"flips",totalsteps,flush=True)
        pool.append((val,rng.random(),bits.copy()))
        pool.sort(key=lambda t:(t[0],t[1]))
        del pool[14:]
        parts = defect_vertices(a,b)
        for rep in range(16 if lib else 32):
            if monotonic()-start > 281:
                break
            order = list(range(25))
            hit = hitsets(parts)
            if rep%3!=0:
                for v in hit[:2]:
                    order.remove(v)
                    order.insert(rng.randrange(25),v)
            # All defect sets outside the relocated vertices are unchanged.
            free = {order.index(v) for v in hit}
            free.update(rng.sample(range(25),[1,2,4,6,8][rep%5]))
            ans = repair(permute(bits,order),free,[0,.035,.09,.16][rep%4],
                         [4500,8500,14000][rep%3],["m22","g4","cadical195"][rep%3])
            repairs += 1
            if ans is not None:
                certificate(ans)
                return
        if epoch%6==0:
            print("epoch",epoch,"flips",totalsteps,"SAT repair attempts",repairs,
                  "seconds",round(monotonic()-start,1),flush=True)
    if record[1] is not None:
        a,b = defects(record[1])
        print("No zero-defect model in this run. Closest graph: red K5",len(a),
              "blue AP6",len(b),"lex red mask",
              hex(sum(1<<i for i,z in enumerate(record[1]) if z)),
              "flips",totalsteps,"repairs",repairs,flush=True)

try:
    search()
finally:
    tmp.cleanup()
```
