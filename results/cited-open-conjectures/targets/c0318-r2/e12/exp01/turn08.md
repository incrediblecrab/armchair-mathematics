```python
import ctypes as ct
import hashlib
import itertools
import shutil
import subprocess
import tempfile
import time
from functools import lru_cache
from math import comb
from pathlib import Path

import numpy as np

start = time.monotonic()
M = comb(26, 13) // 14
ch = [tuple(sorted(((i-1) % 16, (i+1) % 16))) for i in range(16)]
ch += [tuple(sorted((i, (i+d) % 16))) for d in range(3, 8) for i in range(16)]
ch += [(i, i+8) for i in range(8)]
bit = {e: k for k, e in enumerate(ch)}
assert len(bit) == 104

@lru_cache(None)
def triang(i, j):
    if j-i <= 2:
        return np.zeros((1, 2), np.uint64)
    parts = []
    for k in range(i+1, j):
        m = [0, 0]
        for e in ((i, k), (k, j)):
            if e in bit:
                h = bit[e]
                m[h//64] |= 1 << (h % 64)
        parts.append((triang(i, k)[:, None, :] | triang(k, j)[None, :, :] |
                      np.array(m, np.uint64)).reshape(-1, 2))
    return np.concatenate(parts)

T = triang(0, 15)
triang.cache_clear()
assert len(T) == comb(28, 14) // 15 == 2674440

def ids(x):
    return np.flatnonzero(x).astype(np.int32)

def meets(x, u):
    return ((x[:, 0] & u[0]) | (x[:, 1] & u[1])) != 0

def key(t):
    return int(T[t, 0]) | (int(T[t, 1]) << 64)

ear = (T[:, 0] & np.uint64(65535)).astype(np.uint16)
pc = np.fromiter((i.bit_count() for i in range(65536)), np.uint8)
ne = pc[ear]
last = [(4, 6, 6), (5, 5, 6)]
code = np.full(65536, -1, np.int8)
for i, j, k in itertools.combinations(range(16), 3):
    g = tuple(sorted((j-i, k-j, 16+i-k)))
    if g in last:
        code[(1 << i) | (1 << j) | (1 << k)] = 12 + last.index(g)
cl = code[ear]
active = (ne >= 4) | (cl >= 12)
assert [int(np.count_nonzero(cl == i)) for i in (12, 13)] == [38864, 43264]
assert np.count_nonzero(active & (ne == 3)) == 82128
assert np.count_nonzero(ne >= 4) == 2281224
perms = [[bit[tuple(sorted(((sg*i+r) % 16, (sg*j+r) % 16)))] for i, j in ch]
         for sg in (-1, 1) for r in range(16)]
print("Restarting all 82,128 remaining three-ear anchors, including the partial class from turn 7.",
      flush=True)

src = r"""
#include <algorithm>
#include <cstdint>
#include <vector>
using U=uint64_t;
struct X{U a,b;};
static U rnd(U&s){
  U z=(s+=0x9e3779b97f4a7c15ULL);
  z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
  z=(z^(z>>27))*0x94d049bb133111ebULL;
  return z^(z>>31);
}
static bool hit(X x,X y){return (x.a&y.a)|(x.b&y.b);}
template<class F> void bits(X v,F f){
  for(U t=v.a;t;t&=t-1)f(__builtin_ctzll(t));
  for(U t=v.b;t;t&=t-1)f(64+__builtin_ctzll(t));
}
struct Index {
  int N,W;std::vector<U> v;
  Index(int n):N(n),W((n+63)/64),v(104*W){}
  void toggle(int i,X x){
    bits(x,[&](int k){v[k*W+(i>>6)]^=1ULL<<(i&63);});
  }
};
struct Query {
  const U *p[104];int W,N,n=0;
  Query(const Index& idx,X x):W(idx.W),N(idx.N){
    bits(x,[&](int k){p[n++]=idx.v.data()+k*W;});
  }
  U ok(int w)const{
    U v=0;
    if(n==13 || n==26){
      v=p[0][w]|p[1][w]|p[2][w]|p[3][w]|p[4][w]|p[5][w]|p[6][w]|
        p[7][w]|p[8][w]|p[9][w]|p[10][w]|p[11][w]|p[12][w];
      if(n==26)v|=p[13][w]|p[14][w]|p[15][w]|p[16][w]|p[17][w]|p[18][w]|p[19][w]|
                  p[20][w]|p[21][w]|p[22][w]|p[23][w]|p[24][w]|p[25][w];
    }else for(int i=0;i<n;i++)v|=p[i][w];
    v=~v;
    if(w==W-1 && (N&63))v&=(1ULL<<(N&63))-1;
    return v;
  }
  template<class F> bool visit(U&s,int lim,const U* avail,F f)const{
    int w=rnd(s)%W,shift=rnd(s)&63;
    for(int t=0;t<std::min(lim,W);t++,w=(w+1==W?0:w+1)){
      if(avail && !avail[w])continue;
      U v=ok(w);if(avail)v&=avail[w];
      U a=(v>>shift)|(v<<((-shift)&63));
      while(a){
        int j=(__builtin_ctzll(a)+shift)&63;a&=a-1;
        if(f(64*w+j))return true;
      }
    }
    return false;
  }
  int find(U&s,int lim)const{
    int b=-1;visit(s,lim,nullptr,[&](int j){b=j;return true;});return b;
  }
};
extern "C" int pairs(int N,int R,const X*l,const X*r,int*m,U s){
  Index idx(R);std::vector<U> avail(idx.W,~0ULL);
  std::vector<int> inv(R,-1),left,right;
  for(int j=0;j<R;j++)idx.toggle(j,r[j]);
  for(int i=0;i<N;i++){
    m[i]=-1;Query q(idx,l[i]);
    q.visit(s,idx.W,avail.data(),[&](int b){
      m[i]=b;inv[b]=i;avail[b>>6]^=1ULL<<(b&63);return true;
    });
    if(m[i]<0)left.push_back(i);
  }
  for(int j=0;j<R;j++)if(inv[j]<0)right.push_back(j);
  for(int pass=0;pass<2 && !right.empty();pass++){
    for(int i:left)if(m[i]<0 && !right.empty()){
      int h=rnd(s)%right.size(),t=right[h];
      auto take=[&](){right[h]=right.back();right.pop_back();};
      if(!hit(l[i],r[t])){m[i]=t;inv[t]=i;take();continue;}
      Query q(idx,l[i]);
      q.visit(s,384,nullptr,[&](int b){
        int k=inv[b];if(k<0 || hit(l[k],r[t]))return false;
        m[k]=t;inv[t]=k;m[i]=b;inv[b]=i;take();return true;
      });
    }
  }
  return std::count(m,m+N,-1);
}
extern "C" void assign(int N,int M,const X*x,const X*seeds,int *m,int stage,U s){
  Index base(M);for(int b=0;b<M;b++)base.toggle(b,seeds[b]);
  Index live=base;
  std::vector<X> u(seeds,seeds+M);
  std::vector<int> first(M,-1),next(N,-1),todo;
  auto add=[&](int i,int b){
    m[i]=b;next[i]=first[b];first[b]=i;live.toggle(b,x[i]);
    u[b].a^=x[i].a;u[b].b^=x[i].b;
  };
  auto drop=[&](int i,int b){
    int *p=&first[b];while(*p!=i)p=&next[*p];*p=next[i];
    live.toggle(b,x[i]);u[b].a^=x[i].a;u[b].b^=x[i].b;m[i]=-1;
  };
  for(int i=0;i<N;i++){int b=m[i];if(b<0)todo.push_back(i);else add(i,b);}
  if(stage==0 && todo.size()>30000){
    std::vector<int> score(N);
    for(int i:todo){
      Query q(live,x[i]);int z=0;
      for(int j=0;j<32;j++)z+=__builtin_popcountll(q.ok(rnd(s)%q.W));
      score[i]=z*8-32*__builtin_popcount((unsigned)x[i].a&65535);
    }
    std::stable_sort(todo.begin(),todo.end(),[&](int i,int j){return score[i]<score[j];});
  }
  for(int i:todo){
    Query q(live,x[i]);int best=-1,sc=-100;
    if(!stage){
      for(int a=0;a<4;a++){
        int b=q.find(s,24);if(b<0)continue;
        int z=__builtin_popcount((unsigned)u[b].a&65535);
        if(z>sc){best=b;sc=z;}
      }
      if(best<0)best=q.find(s,384);
    }else best=q.find(s,q.W);
    if(best>=0){add(i,best);continue;}
    if(!stage)continue;
    Query qb(base,x[i]);int trials=0;
    qb.visit(s,qb.W,nullptr,[&](int b){
      int a=-1,c=-1;
      for(int k=first[b];k>=0;k=next[k])if(hit(x[i],x[k])){
        if(a<0)a=k;else if(c<0 && stage>=3)c=k;else return false;
      }
      if(a<0){add(i,b);return true;}
      int lim=stage==1?96:(stage==2?600:1600);
      Query qa(live,x[a]);int da=qa.find(s,lim);
      if(da>=0){
        int dc=-1;
        if(c>=0){
          Query qc(live,x[c]);
          qc.visit(s,lim,nullptr,[&](int j){if(j==da)return false;dc=j;return true;});
        }
        if(c<0 || dc>=0){
          drop(a,b);add(a,da);
          if(c>=0){drop(c,b);add(c,dc);}
          add(i,b);return true;
        }
      }
      return ++trials>=(stage==1?32:(stage==2?128:400));
    });
  }
}
extern "C" int verify(int N,int M,const X*x,const int*m,int *loads){
  std::vector<X> u(M,X{0,0});
  for(int i=0;i<N;i++){
    int b=m[i];if(b==-1)continue;
    if(b<0 || b>=M || hit(u[b],x[i]))return i;
    u[b].a|=x[i].a;u[b].b|=x[i].b;loads[b]++;
  }
  return -1;
}
"""
tmp = tempfile.TemporaryDirectory(prefix="kalai8-")
w = Path(tmp.name)
(w/"s.cc").write_text(src)
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
subprocess.run([cc, "-O3", "-std=c++17", "-march=native", "-shared", "-fPIC",
                str(w/"s.cc"), "-o", str(w/"s.so")], check=True)
lib = ct.CDLL(str(w/"s.so"))
I, P, S = ct.c_int, ct.c_void_p, ct.c_uint64
lib.pairs.argtypes = [I, I, P, P, P, S]
lib.pairs.restype = I
lib.assign.argtypes = [I, I, P, P, P, I, S]
lib.assign.restype = None
lib.verify.argtypes = [I, I, P, P, P]
lib.verify.restype = I

def match(l, r, seed):
    l, r = np.ascontiguousarray(l), np.ascontiguousarray(r)
    m = np.empty(len(l), np.int32)
    miss = lib.pairs(len(l), len(r), l.ctypes.data, r.ctypes.data, m.ctypes.data, seed)
    good = m >= 0
    assert miss == np.count_nonzero(~good)
    assert np.all(m[good] < len(r)) and len(np.unique(m[good])) == good.sum()
    assert not np.any(l[good] & r[m[good]])
    free = np.ones(len(r), bool)
    free[m[good]] = False
    return m, free

def verify(owner, target):
    assert np.array_equal(owner >= 0, target)
    loads = np.zeros(M, np.int32)
    assert lib.verify(len(T), M, T.ctypes.data, owner.ctypes.data, loads.ctypes.data) == -1
    assert loads.sum() == np.count_nonzero(target)
    return loads

def elapsed():
    return time.monotonic()-start

class Budget(Exception):
    pass

for ci, (a, b, c) in enumerate(last, 12):
    tips = (0, a, a+b)
    oriented = ids(ear == sum(1 << j for j in tips))
    physical = ids(cl == ci)
    bymask = {key(t): int(t) for t in physical}
    assert len(bymask) == len(physical)
    unseen = set(bymask.values())
    reps, images, features = [], [], []
    for t in oriented:
        if t not in unseen:
            continue
        z = key(t)
        ks = [k for k in range(104) if z >> k & 1]
        assert len(ks) == 13
        orbit = {bymask[sum(1 << p[k] for k in ks)] for p in perms}
        assert t in orbit and orbit <= unseen
        unseen -= orbit
        reps.append(t)
        images.append(np.array(sorted(orbit), np.int32))
        branches = [[], [], []]
        for k in ks:
            i, j = ch[k]
            for u, v in ((i, j), (j, i)):
                length = (v-u) % 16
                inside = [q for q, tip in enumerate(tips) if 0 < (tip-u) % 16 < length]
                if len(inside) == 1:
                    q = inside[0]
                    branches[q].append((length, (tips[q]-u) % 16))
        fv = []
        for br in branches:
            br.sort()
            assert br and br[0] == (2, 1) and len({l for l, _ in br}) == len(br)
            p = [z for _, z in br]
            fv.extend([len(p), sum(p), *[p[min(i, len(p)-1)] for i in range(1, 12)]])
        features.append(fv)
    assert not unseen and np.array_equal(np.sort(np.concatenate(images)), physical)
    reps = np.array(reps, np.int32)
    feats = np.array(features, np.int16)
    rng = np.random.default_rng(166000+ci)
    flags = sum((((ear >> j) & 1).astype(np.uint8) << h) for h, j in enumerate(tips))
    groups = [ids(active & (flags == k)) for k in range(1, 8)]
    for v in groups:
        rng.shuffle(v)
    one, two, ab, four, ac, bc, abc = groups
    owner0 = np.full(len(T), -1, np.int32)
    seeds = np.zeros((M, 2), np.uint64)
    nb = 0

    def new(v):
        global nb
        ix = np.arange(nb, nb+len(v), dtype=np.int32)
        nb += len(v)
        assert nb <= M
        seeds[ix] = T[v]
        owner0[v] = ix
        return ix

    new(abc)
    for double, single, h in ((ac, two, 0), (bc, one, 1)):
        q = new(double)
        m, free = match(T[double], T[single], 166100+10*ci+h)
        g = m >= 0
        owner0[single[m[g]]] = q[g]
        seeds[q[g]] |= T[single[m[g]]]
        if h:
            one = single[free]
        else:
            two = single[free]
    qab = new(ab)
    qa = new(one)
    m, free = match(T[one], T[two], 166102+10*ci)
    g = m >= 0
    owner0[two[m[g]]] = qa[g]
    seeds[qa[g]] |= T[two[m[g]]]
    qb = new(two[free])
    need = np.concatenate((qa, qb, qab))
    m, free = match(seeds[need], T[four], 166103+10*ci)
    g = m >= 0
    owner0[four[m[g]]] = need[g]
    seeds[need[g]] |= T[four[m[g]]]
    if nb + free.sum() > M:
        print("Seed extension stalled (not a Hall deficit)", ci, nb, int(free.sum()), flush=True)
        break
    new(four[free])
    perm = rng.permutation(np.arange(M, dtype=np.int32))
    seeds[perm] = seeds.copy()
    pos = owner0 >= 0
    owner0[pos] = perm[owner0[pos]]
    sv = verify(owner0, active & (flags != 0))
    print("class", ci, (a, b, c), "physical / orbits", len(physical), len(reps),
          "verified seed histogram", np.bincount(sv).tolist(), flush=True)

    def union(g):
        return np.bitwise_or.reduce(T[reps[g]], axis=0)

    root = np.arange(len(reps), dtype=np.int32)
    D = ids(active & (flags == 0) & meets(T, union(root)))
    rng.shuffle(D)
    proved = np.zeros(len(reps), bool)
    physical_proved = np.zeros(len(T), bool)
    digest = hashlib.sha256()
    leaves = []
    incidences = checks = 0

    def visit(g, rows, own, node):
        global incidences, checks
        if elapsed() > 278:
            raise Budget
        x = T[rows]
        for stage in range(5):
            n = int(np.count_nonzero(own < 0))
            if not n:
                break
            if len(g) > 1 and ((stage == 1 and n > 48000) or
                               (stage == 2 and n > 7000) or (stage == 3 and n > 600)):
                break
            if elapsed() > 278:
                raise Budget
            lib.assign(len(x), M, x.ctypes.data, seeds.ctypes.data, own.ctypes.data,
                       min(stage, 3), 1660000000+1000000*ci+31*node+stage)
        bad = ids(own < 0)
        if not len(bad):
            owner = owner0.copy()
            owner[rows] = own
            target = active & meets(T, union(g))
            loads = verify(owner, target)
            h = hashlib.sha256(owner.astype("<i4", copy=False).tobytes()).digest()
            digest.update(reps[g].astype("<i4").tobytes()+h)
            assert not np.any(proved[g])
            proved[g] = True
            mem = np.concatenate([images[i] for i in g])
            assert not np.any(physical_proved[mem])
            physical_proved[mem] = True
            leaves.append(node)
            incidences += int(loads.sum())
            checks += int(np.dot(loads.astype(np.int64), loads-1)//2)
            if len(leaves) == 1 or len(leaves) % 16 == 0:
                print(" verified leaf", node, "representatives", len(g), "pool", int(loads.sum()),
                      "histogram", np.bincount(loads).tolist(), "owner", h.hex()[:24], flush=True)
            return
        if len(g) == 1:
            print("singleton stall", int(reps[g[0]]), "unplaced", len(bad), flush=True)
            return
        sm = x[bad[::max(1, len(bad)//768)]]
        sn = x[::max(1, len(x)//768)]
        best = None
        seen = set()
        for j in range(feats.shape[1]):
            z = feats[g, j]
            for cut in np.unique(np.quantile(z, [.33, .50, .67], method="nearest")):
                choose = z <= cut
                sz = int(choose.sum())
                if min(sz, len(g)-sz) < max(1, len(g)//10):
                    continue
                tag = choose.tobytes()
                if tag in seen:
                    continue
                seen.add(tag)
                gg = (g[choose], g[~choose])
                us = [union(h) for h in gg]
                costs = [.70*meets(sm, u).mean()+.30*meets(sn, u).mean() for u in us]
                val = max(costs)+.45*min(costs)+.03*abs(2*sz/len(g)-1)
                if best is None or val < best[0]:
                    best = (val, gg, us)
        if best is None:
            gg = np.array_split(g, 2)
            us = [union(h) for h in gg]
        else:
            _, gg, us = best
        for k, (h, u) in enumerate(zip(gg, us)):
            take = meets(x, u)
            visit(h, rows[take], own[take], 2*node+k)

    try:
        visit(root, D, np.full(len(D), -1, np.int32), 1)
    except Budget:
        pass
    print("class result", ci, "physical", int(physical_proved.sum()), "/", len(physical),
          "orbits", int(proved.sum()), "/", len(reps), "certificates", len(leaves),
          "covered incidences", incidences, "within-bin pairs", checks, "digest", digest.hexdigest(),
          "leaf IDs", leaves, "seconds", round(elapsed(), 1), flush=True)
    assert np.all(active[physical_proved])
    active[physical_proved] = False
    if not proved.all():
        print("proved bitmap (ascending oriented representatives, little bit order)",
              np.packbits(proved, bitorder="little").tobytes().hex(), flush=True)
        break
    assert np.array_equal(ids(physical_proved), physical)
    print("PEELED", ci, "remaining three-ear", int(np.count_nonzero(active & (ne == 3))), flush=True)

low = int(np.count_nonzero(active & (ne <= 3)))
rescap = 2218384 // 3
print("unpeeled low-ear", low, "high-ear", int(np.count_nonzero(active & (ne >= 4))),
      "terminal upper bound using supplied residual certificate", rescap + low,
      "ear-star lower bound", M, flush=True)
if low <= M-rescap:
    assert max(M, rescap+low) == M
    print("THRESHOLD CERTIFIED: earliest peeled anchor or terminal residual gives upper bound", M,
          "; exact n=16 maximum", M, flush=True)
```
