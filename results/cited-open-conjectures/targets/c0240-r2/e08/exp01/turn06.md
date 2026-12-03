```python
from collections import defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def rotations(x, p):
    return tuple(((x << h) | (x >> (p-h))) & ((1 << p)-1) for h in range(p))

# Compute the overlap of the two STRICT searches, so that the gain from
# relaxing the test in both orientations can be reported without double counting.
def strict_table(p):
    N = 1 << p
    rot = [rotations(x, p) for x in range(N)]
    types = sorted({min(r) for r in rot} - {0, N-1})
    Z = [sum(1 << x for x in range(N) if not x & s) for s in range(N)]
    layers = {1: ((1 << len(types))-1,)}
    for d in range(p):
        owner, good, incoming = {}, {}, defaultdict(set)
        for U, paths in layers.items():
            W = tuple(bits(U))
            remaining = ((1 << N)-1) ^ U
            while remaining:
                x = (remaining & -remaining).bit_length()-1
                coset = sum(1 << (x ^ y) for y in W)
                remaining ^= coset
                V = U | coset
                if V not in owner:
                    vs = tuple(bits(V))
                    for h in range(p):
                        owner[sum(1 << rot[y][h] for y in vs)] = V
                    good[V] = sum(1 << i for i,t in enumerate(types)
                                  if len({(V & Z[s]).bit_count() for s in rot[t]}) == 1)
                v = owner[V]
                incoming[v].update(q & good[v] for q in paths)
        layers = {}
        for v, qs in incoming.items():
            maximal = []
            for q in sorted(qs, key=int.bit_count, reverse=True):
                if not any(q & a == q for a in maximal):
                    maximal.append(q)
            layers[v] = maximal
    top, = layers.values()
    ok = bytearray(1 << len(types))
    for q in top:
        x = q
        while x:
            ok[x] = 1
            x = (x-1) & q
    ok[0] = 1
    return types, sorted(top), ok

t5, top5, ok5 = strict_table(5)
t7, top7, ok7 = strict_table(7)
assert top5 == [1, 12, 18, 32] and len(top7) == 60

# A case whose relaxed certificate actually requires two different rotation
# types on the same edge, rather than a single type in different positions.
rows = [31, 15, 16, 31, 0, 0, 0]
cols = [sum(1 << j for j,s in enumerate(rows) if s >> h & 1) for h in range(5)]
def collection(ss,p,types):
    used = {min(rotations(s,p)) for s in ss} - {0, (1 << p)-1}
    return sum(1 << types.index(s) for s in used)
assert not ok5[collection(rows,5,t5)] and not ok7[collection(cols,7,t7)]
basis = (1,2,4,8,16)
U, ks = {0}, []
witnesses = sorted({v for s in cols for v in rotations(s,7)})
for x in basis:
    V = U | {x ^ y for y in U}
    A = []
    for h in range(5):
        a = 0
        for j,s in enumerate(rows):
            r = rotations(s,5)[h]
            if len({y & r for y in V}) > len({y & r for y in U}):
                a |= 1 << j
        A.append(a)
    assert sorted(A) == [11,11,11,11,13]
    ks.append(A[0].bit_count())
    print("basis row", x, "A_h", A)
    U = V
assert sum(ks) == sum(map(int.bit_count,rows)) == 15

# Exact clique decision on the ORIGINAL agreement graph, without compression.
# Translate one clique vertex to zero; then a surplus requires a 16-clique
# amongst its nonzero neighbors. Greedy coloring only supplies pruning bounds.
def eligible(d):
    return any(d & w == 0 for w in witnesses)
D = [d for d in range(1,128) if eligible(d)]
D.sort(key=lambda d: (-sum(eligible(d ^ y) for y in D0), d)) if False else None
deg = {d:sum(eligible(d ^ y) for y in D) for d in D}
D.sort(key=lambda d:(-deg[d],d))
adj = [sum(1 << j for j,y in enumerate(D) if x != y and eligible(x ^ y)) for x in D]
calls = 0
def has_clique(P,k):
    global calls
    calls += 1
    if k <= 1:
        return bool(P) or k == 0
    order, bound, left, c = [], [], P, 0
    while left:
        c += 1
        q = left
        while q:
            b = q & -q
            j = b.bit_length()-1
            left ^= b
            q &= ~b & ~adj[j]
            order.append(j)
            bound.append(c)
    while order:
        if bound.pop() < k:
            return False
        j = order.pop()
        if has_clique(P & adj[j], k-1):
            return True
        P ^= 1 << j
    return False
star = [x for x in range(128) if not x & 11]
assert len(star) == 16 and all(eligible(x ^ y) for x in star for y in star)
assert not has_clique((1 << len(D))-1,16)
print("rows", rows, "transposed", cols, "strict both false; direct agreement omega 16;",
      "nonzero neighbors",len(D),"induced edges",sum(a.bit_count() for a in adj)//2,
      "search calls",calls,"exact order-35 maximum",16**5,flush=True)

# Independent joint Burnside calculation. For each affine map pair, enumerate
# fixed matrices with a strict p=5 flag. There are four disjoint maximal
# partial-type collections, intersecting only on matrices with no partial row.
# At each leaf test the strict p=7 predicate on the actual transposed columns.
src = r'''
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <algorithm>
using namespace std;
struct Aff{int a,b,weight;};
vector<Aff> conj(int p){
    vector<Aff> v{{1,0,1},{1,1,p-1}};
    for(int a=2;a<p;a++)v.push_back({a,0,p});
    return v;
}
vector<int> typ(int p){
    int n=1<<p,idx=0;vector<int> tb(n);
    for(int s=1;s<n-1;s++){
        int r=s;for(int h=1;h<p;h++)r=min(r,((s<<h)|(s>>(p-h)))&(n-1));
        tb[s]=r==s?(1<<idx++):tb[r];
    }
    return tb;
}
int main(){
    vector<unsigned char> ok(1<<18);
    assert(fread(ok.data(),1,ok.size(),stdin)==ok.size());
    auto t5=typ(5),t7=typ(7);
    long long sc[36]{},both[36]{};
    for(Aff g:conj(7))for(Aff f:conj(5)){
        int perm[32]{};
        for(int s=0;s<32;s++)for(int h=0;h<5;h++)if(s>>h&1)
            perm[s]|=1<<((f.a*h+f.b)%5);
        for(int allow:{0,1,12,18,32}){
            int weight=g.weight*f.weight*(allow?1:-3);
            vector<vector<pair<uint64_t,int>>> opts;
            int seen=0;
            for(int j=0;j<7;j++)if(!(seen>>j&1)){
                vector<int> cyc;int u=j;
                do{cyc.push_back(u);seen|=1<<u;u=(g.a*u+g.b)%7;}while(u!=j);
                opts.emplace_back();
                for(int s=0;s<32;s++){
                    int t=s,b=0;uint64_t cols=0;bool good=true;
                    for(int i:cyc){
                        if(t5[t]&~allow){good=false;break;}
                        for(int h=0;h<5;h++)if(t>>h&1)cols|=uint64_t(1)<<(7*h+i);
                        b+=__builtin_popcount((unsigned)t);t=perm[t];
                    }
                    if(good&&s==t)opts.back().emplace_back(cols,b);
                }
            }
            auto rec=[&](auto&self,int j,uint64_t cols,int b)->void{
                if(j==(int)opts.size()){
                    sc[b]+=weight;
                    int mask=0;for(int h=0;h<5;h++)mask|=t7[(cols>>(7*h))&127];
                    if(ok[mask])both[b]+=weight;
                    return;
                }
                for(auto op:opts[j])self(self,j+1,cols|op.first,b+op.second);
            };rec(rec,0,0,0);
        }
    }
    for(int b=4;b<=25;b++){
        assert(sc[b]%840==0&&both[b]%840==0);
        printf("%d %lld %lld\n",b,sc[b]/840,both[b]/840);
    }
}
'''
with TemporaryDirectory(dir=".") as d:
    w = Path(d).resolve()
    (w/"joint.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-O3","-std=c++17",
                    "joint.cpp","-o","joint"],cwd=w,check=True)
    out = subprocess.run([str(w/"joint")],cwd=w,input=ok7,capture_output=True,check=True)
s7 = [28,83,290,809,1404,3331,8479,11952,18520,45747,72187,94091,209189,434283,
      434283,209189,94091,72187,45747,18520,11952,8479]
union = [49,150,422,948,1645,4592,9739,16990,27524,56394,91763,121871,234401,
         470407,467608,234691,118448,90893,56320,29224,17738,11757]
print("b strict5 strict_overlap strict_union net_new_from_relaxation")
tot = [0]*4
for line in out.stdout.splitlines():
    b,s5,over = map(int,line.split())
    su = s5+s7[b-4]-over
    row = [s5,over,su,union[b-4]-su]
    assert all(x>=0 for x in row)
    tot = [a+c for a,c in zip(tot,row)]
    print(b,*row)
assert tot[0] == 87810 and tot[2]+tot[3] == 2063574
print("sum",*tot)
```
