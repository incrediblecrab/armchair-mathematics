```python
import itertools as it
import subprocess
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx
import numpy as np

# Rebuild the census in this run; no files from earlier runs are needed.
start = time.monotonic()
def partitions(n, lo=3):
    if n == 0:
        yield ()
    for k in range(lo, n+1):
        for rest in partitions(n-k, k):
            yield (k,) + rest

def factor_reps(n, parts):
    identity = list(range(n))
    edges, gens = [], []
    s = prev = 0
    for k in parts:
        c = identity[s:s+k]
        edges.extend((c[i], c[(i+1) % k]) for i in range(k))
        for image in (c[1:]+c[:1], c[::-1]):
            g = identity.copy()
            g[s:s+k] = image
            gens.append(g)
        if prev == k:
            g = identity.copy()
            g[s-k:s], g[s:s+k] = c, identity[s-k:s]
            gens.append(g)
        s, prev = s+k, k
    def code(a,b):
        return min(a,b)*n + max(a,b)
    forbidden = {code(*e) for e in edges}
    maps = [[code(g[e//n],g[e%n]) for e in range(n*n)] for g in gens]
    def match(rem):
        if not rem:
            yield ()
            return
        a, *tail = rem
        for i,b in enumerate(tail):
            e = code(a,b)
            if e not in forbidden:
                for m in match(tail[:i]+tail[i+1:]):
                    yield (e,)+m
    seen = set()
    for m in match(identity):
        if m in seen:
            continue
        seen.add(m)
        todo = [m]
        while todo:
            u = todo.pop()
            for g in maps:
                v = tuple(sorted(g[e] for e in u))
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
        yield edges + [divmod(e,n) for e in m]

def key(g):
    rows = []
    for u in g:
        d = nx.single_source_shortest_path_length(g,u)
        rows.append(tuple(sorted(Counter(
            (min(d[a],d[b]),max(d[a],d[b])) for a,b in g.edges()
        ).items())))
    return tuple(sorted(rows))

bases, jobs, index = [], [], []
for n in range(4,15,2):
    buckets = defaultdict(list)
    for parts in partitions(n):
        for edges in factor_reps(n,parts):
            g = nx.Graph()
            g.add_nodes_from(range(n))
            g.add_edges_from(edges)
            if not nx.is_connected(g) or nx.has_bridges(g):
                continue
            bucket = buckets[key(g)]
            if any(nx.is_isomorphic(g,h) for h in bucket):
                continue
            bucket.append(g)
            roots = set(g)
            for aut in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter():
                roots.difference_update(v for v in range(n) if aut[v]<v)
            adj = [sum(1<<w for w in g[v]) for v in range(n)]
            for r in sorted(roots):
                index.append((len(bases),r))
                jobs.append(" ".join(map(str,[n,r,*adj])))
            bases.append(g)
print("Rebuilt bases and deletion orbits:",len(bases),len(index),flush=True)
assert (len(bases),len(index)) == (587,4913)

src = r"""
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
constexpr int K=17,W=(K*K*K+63)/64;
int n,r,adj[14],p[3],ball[4][14],ord[14],usedcol[4],id[2][2][3][4];
int rad[4]={1,1,2,3};
uint64_t rec[2+W];
int pop(int x) {return __builtin_popcount((unsigned)x);}
int profile(int v) {
    int b=1<<v;
    int a0=!(usedcol[0]&b), a1=!(usedcol[1]&b);
    int c=usedcol[2]&b ? 0 : usedcol[2]&ball[1][v] ? 1 : 2;
    int d=usedcol[3]&b ? 0 : usedcol[3]&ball[1][v] ? 1 :
          usedcol[3]&ball[2][v] ? 2 : 3;
    return id[a0][a1][c][d];
}
void dfs(int j) {
    if(j==n-1) {
        ++rec[1];
        int t=(profile(p[0])*K+profile(p[1]))*K+profile(p[2]);
        rec[2+t/64] |= uint64_t(1)<<(t%64);
        return;
    }
    int v=ord[j],b=1<<v;
    for(int c=0;c<4;++c) if(!(ball[rad[c]][v]&usedcol[c])) {
        usedcol[c]|=b;
        dfs(j+1);
        usedcol[c]^=b;
    }
}
int main() {
    int z=0;
    for(int a=0;a<2;++a)for(int b=0;b<2;++b)for(int c=0;c<3;++c)
      for(int d=0;d<4;++d)if((!a)+(!b)+(!c)+(!d)==1)id[a][b][c][d]=z++;
    assert(z==K);
    while(cin>>n>>r) {
        for(int i=0;i<n;++i)cin>>adj[i];
        fill(rec,rec+2+W,0);
        int k=0;
        for(int i=0;i<n;++i)if(adj[r]&(1<<i))p[k++]=i;
        assert(k==3);
        adj[r]=0;
        for(int i=0;i<n;++i){adj[i]&=~(1<<r);ball[0][i]=1<<i;}
        k=0;
        for(int i=0;i<3;++i)for(int j=i+1;j<3;++j,++k)
            if(adj[p[i]]&(1<<p[j]))rec[0]|=1<<k;
        for(int t=1;t<=3;++t)for(int i=0;i<n;++i){
            ball[t][i]=ball[t-1][i];
            for(int x=adj[i];x;x&=x-1)
                ball[t][i]|=ball[t-1][__builtin_ctz((unsigned)x)];
        }
        int used=0;
        for(int j=0;j<n-1;++j){
            int best=-1,score=-1;
            for(int i=0;i<n;++i)if(i!=r && !(used&(1<<i))){
                int s=((pop(adj[i]&used)*16+pop(ball[2][i]&used))*16+
                       pop(ball[3][i]&used))*4+pop(adj[i]);
                if(s>score){score=s;best=i;}
            }
            ord[j]=best;used|=1<<best;
        }
        dfs(0);
        cout.write(reinterpret_cast<const char*>(rec),sizeof(rec));
    }
}
"""
with tempfile.TemporaryDirectory() as tmp:
    cc = Path(tmp)/"enum.cpp"
    exe = Path(tmp)/"enum"
    cc.write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(cc),"-o",str(exe)],check=True)
    raw = subprocess.run([str(exe)],input=("\n".join(jobs)+"\n").encode(),
                         stdout=subprocess.PIPE,check=True).stdout

data = np.frombuffer(raw,dtype=np.uint64).reshape(len(jobs),79)
sigbytes = data[:,2:].astype("<u8",copy=True).view(np.uint8)
cube = np.unpackbits(sigbytes,axis=1,bitorder="little")[:,:17**3].reshape(-1,17,17,17)
pairs = [(0,1),(0,2),(1,2)]
def perm_mask(m,p):
    return sum(1<<j for j,(a,b) in enumerate(pairs)
               if m & (1<<pairs.index(tuple(sorted((p[a],p[b]))))))
left, right = {}, {}
canonical = [None]*len(jobs)
for p in it.permutations(range(3)):
    v = cube.transpose((0,)+tuple(i+1 for i in p)).reshape(len(jobs),-1)
    packed = np.packbits(v,axis=1,bitorder="little")
    masks = [perm_mask(m,p) for m in range(8)]
    for j,row in enumerate(packed):
        typ = (masks[int(data[j,0])],int.from_bytes(row.tobytes(),"little"))
        if p == (0,1,2):
            left.setdefault(typ,j)
        right.setdefault(typ,(j,p))
        if canonical[j] is None or typ < canonical[j]:
            canonical[j] = typ

radii = (1,1,2,3)
profiles = [p for p in it.product(*(range(s+1) for s in radii)) if p.count(0)==1]
assert len(profiles)==17
for j,(h,r) in enumerate(index):
    g = bases[h]
    if len(g)>6:
        break
    ports = sorted(g[r])
    f = g.copy()
    f.remove_node(r)
    vs = sorted(f)
    ds = dict(nx.all_pairs_shortest_path_length(f))
    cnt = bits = 0
    for c in it.product(range(4),repeat=len(vs)):
        if any(c[a]==c[b] and ds[vs[a]][vs[b]]<=radii[c[a]]
               for a,b in it.combinations(range(len(vs)),2)):
            continue
        cnt += 1
        t = 0
        for v in ports:
            pr = tuple(min([s]+[ds[v][w] for w,k in zip(vs,c) if k==i])
                       for i,s in enumerate(radii))
            t = t*17+profiles.index(pr)
        bits |= 1<<t
    assert (cnt,bits)==(int(data[j,1]),int.from_bytes(sigbytes[j].tobytes(),"little"))

for n in range(4,15,2):
    ix = [i for i,(h,r) in enumerate(index) if len(bases[h])==n]
    sizes = [canonical[i][1].bit_count() for i in ix]
    print("order/bases/orbits/labelled colourings/min-max distinct triples:",
          n,sum(len(g)==n for g in bases),len(ix),sum(int(data[i,1]) for i in ix),
          (min(sizes),max(sizes)),flush=True)
print("Types: ordered input / all orientations / modulo permutations:",
      len(left),len(right),len(set(canonical)),flush=True)

# cross[t] contains precisely the triples compatible with t across each
# individual join. dmask[t] marks pairs of ports both occupied by D.
ok = [[j for j,q in enumerate(profiles) if all(x+y+1>s for x,y,s in zip(p,q,radii))]
      for p in profiles]
one = [sum(1<<q for q in qs) for qs in ok]
two = [[sum(one[c]<<(17*q) for q in ok[b]) for c in range(17)] for b in range(17)]
cross, dmask = [], []
for a,b,c in it.product(range(17),repeat=3):
    cross.append(sum(two[b][c]<<(289*q) for q in ok[a]))
    pr = [profiles[i] for i in (a,b,c)]
    dmask.append(sum(1<<k for k,(i,j) in enumerate(pairs) if pr[i][3]==pr[j][3]==0))
good = [sum(1<<t for t,m in enumerate(dmask) if not m&adj) for adj in range(8)]
ranking = [(t,1<<t) for t in sorted(range(17**3),key=lambda t:-cross[t].bit_count())]
ltypes = list(left)
all_left = (1<<len(left))-1
cache = {}
universal = [0]*8
def coverage(rm,t):
    # Bit i is a certificate that this single right triple extends to
    # at least one triple of left type i, including both shortcut checks.
    k = (rm,t)
    if k not in cache:
        allowed = cross[t] & good[rm]
        forbidden = dmask[t]
        buf = bytearray((len(left)+7)//8)
        for i,(lm,s) in enumerate(ltypes):
            if not (lm & forbidden) and (s & allowed):
                buf[i//8] |= 1<<(i%8)
        cache[k] = int.from_bytes(buf,"little")
    return cache[k]

def assembled(j1,j2,p):
    g1,r1 = index[j1]
    g2,r2 = index[j2]
    a,b = bases[g1],bases[g2]
    pa,pb = sorted(a[r1]),sorted(b[r2])
    f = nx.Graph()
    f.add_edges_from((u,v) for u,v in a.edges if r1 not in (u,v))
    f.add_edges_from((len(a)+u,len(a)+v) for u,v in b.edges if r2 not in (u,v))
    f.add_edges_from((pa[i],len(a)+pb[p[i]]) for i in range(3))
    return f

def full_cnf(f):
    vs = sorted(f)
    ds = dict(nx.all_pairs_shortest_path_length(f))
    lit = lambda i,c: 1+4*i+c
    clauses = []
    for i in range(len(vs)):
        clauses.append([lit(i,c) for c in range(4)])
        clauses.extend([-lit(i,c),-lit(i,k)] for c,k in it.combinations(range(4),2))
    for i,j in it.combinations(range(len(vs)),2):
        clauses.extend([-lit(i,c),-lit(j,c)] for c,s in enumerate(radii)
                       if ds[vs[i]][vs[j]]<=s)
    return clauses

for (rm,s),(j,p) in right.items():
    if s & universal[rm]:
        continue
    missing = all_left
    for t,b in ranking:
        if s & b:
            covered = coverage(rm,t)
            if covered==all_left:
                universal[rm] |= b
            missing &= ~covered
            if not missing:
                break
    if missing:
        i = (missing & -missing).bit_length()-1
        j1 = left[ltypes[i]]
        f = assembled(j1,j,p)
        print("INCOMPATIBLE",index[j1],index[j],p,"edges",sorted(f.edges()),
              "Petersen?",nx.is_isomorphic(f,nx.petersen_graph()),flush=True)
        from pysat.solvers import Solver
        cnf = full_cnf(f)
        with Solver(name="g4",bootstrap_with=cnf,with_proof=True) as sat:
            assert not sat.solve()
            proof = sat.get_proof()
        with Solver(name="g3",bootstrap_with=cnf) as rup:
            steps = 0
            for line in proof:
                if line.startswith("d"):
                    continue
                clause = list(map(int,line.split()))
                assert clause.pop()==0
                consistent,_ = rup.propagate(assumptions=[-x for x in clause])
                assert not consistent or (not clause and not rup.solve())
                rup.add_clause(clause)
                steps += 1
        print("CNF clauses, proof additions, final proof line:",len(cnf),steps,proof[-1])
        break
else:
    N = len(index)
    print("NO FAILURES. Unordered deletion-orbit pairs including self:",N*(N+1)//2,
          "with six matchings:",3*N*(N+1))
    print("Distinct ordered type tests covered:",len(left)*len(right),
          "cached single-triple coverage computations:",len(cache))
    # Independent full-graph SAT and distance check on all Petersen/Petersen wirings.
    from pysat.solvers import Solver
    jp = next(i for i,(h,r) in enumerate(index)
              if len(bases[h])==10 and nx.is_isomorphic(bases[h],nx.petersen_graph()))
    for p in it.permutations(range(3)):
        f = assembled(jp,jp,p)
        with Solver(name="g3",bootstrap_with=full_cnf(f)) as sat:
            assert sat.solve()
            model = set(sat.get_model())
        vs = sorted(f)
        col = [next(c for c in range(4) if 1+4*i+c in model) for i in range(len(vs))]
        assert all(col[i]!=col[j] or nx.shortest_path_length(f,vs[i],vs[j])>radii[col[i]]
                   for i,j in it.combinations(range(len(vs)),2))
    print("Independent assembled-graph Petersen/Petersen controls: 6/6 SAT")
print("seconds:",round(time.monotonic()-start,1))
```
