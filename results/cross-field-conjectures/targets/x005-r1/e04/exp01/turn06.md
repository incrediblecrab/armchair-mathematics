```python
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import lru_cache
from itertools import combinations
from collections import Counter, deque
from hashlib import sha256
from struct import pack, unpack, iter_unpack
from pysat.solvers import Solver
import shutil, subprocess, time

# Rebuild the ordinary certificate stream byte-for-byte, and export the
# complementary keys. No files or solver models from earlier turns are needed.
native = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
using namespace std;
using L=vector<int>;using P=array<int,2>;
int o[8],K[8],F[9],D[9],sub[16],live_[16],has_[16],im[16][32768];
int op[8],first_[9],colored[8],total,hard;
FILE *ok,*todo;
map<L,L> cache_;
struct Node{int W,F;P x;};vector<Node> v;
L norm(L a){sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());return a;}
const L& lattice(L g){
 g=norm(g);auto it=cache_.find(g);if(it!=cache_.end())return it->second;
 L a=g;set<int>s(g.begin(),g.end());
 for(size_t i=0;i<a.size();i++)for(size_t j=0;j<i;j++)
  for(int z:{a[i]|a[j],a[i]&a[j]})if(s.insert(z).second)a.push_back(z);
 return cache_.emplace(g,norm(a)).first->second;
}
bool assign(int t,int i,P R){
 auto &n=v[t];
 for(int b=0;b<2;b++){
  int H=R[b]&n.W&live_[n.F];n.x[b]=-1;if(!H)continue;
  int W=n.W;for(int j=i;j<8;j++)if(H&~K[j])W&=~K[j];
  if(!W)return false;n.x[b]=__builtin_ctz(W);
 }
 return true;
}
bool dfs(int i,P R){
 for(int t=first_[i];t<(i==8?(int)v.size():colored[i]);t++)if(!assign(t,i,R))return false;
 if(i==8)return true;
 int c=1<<o[i],l=live_[F[i+1]];
 P add={im[c][R[0]&K[i]]&l,im[c][R[1]&K[i]]&l},tested[4];int nt=0;
 for(int f:{2,3,0,1}){
  P hit={0,0};for(int b=0;b<2;b++)hit[(f>>b)&1]|=add[b];
  if(find(tested,tested+nt,hit)!=tested+nt)continue;tested[nt++]=hit;
  if(!assign(colored[i],i+1,hit))continue;op[i]=f;
  if(dfs(i+1,{(R[0]|hit[0])&l,(R[1]|hit[1])&l}))return true;
 }
 return false;
}
void u16(FILE*f,int x){fputc(x&255,f);fputc(x>>8,f);}
void profile(const array<const L*,9>&G){
 total++;v.clear();
 for(int i=0;i<=8;i++){
  first_[i]=v.size();for(int W:*G[i])v.push_back({W,F[i],{-1,-1}});
  if(i<8){colored[i]=v.size();v.push_back({im[1<<o[i]][K[i]],F[i+1],{-1,-1}});}
 }
 bool good=dfs(0,{1,0});FILE*f=good?ok:todo;
 if(good)fputc(0,f);for(int a:o)fputc(a,f);for(int k:K)u16(f,k);
 if(!good){hard++;return;}
 int fs=0;for(int j=0;j<8;j++)fs|=op[j]<<(2*j);u16(f,fs);u16(f,v.size());
 for(auto &n:v)fputc(16*(n.x[0]+1)+n.x[1]+1,f);
}
void rec(int i,L gens,array<const L*,9>&G){
 auto&S=lattice(gens);G[i]=&S;if(!i){profile(G);return;}
 int c=1<<o[i-1],d=D[i-1];L T;for(int W:S){int z=W&has_[c];T.push_back((z|(z>>c))&d);}
 for(int &g:gens)g&=d;gens=norm(gens);gens.push_back(0);
 for(int k:norm(T)){K[i-1]=k;gens.back()=k;rec(i-1,gens,G);}
}
void orders(int i,int n,int*cnt){
 if(i==8){
  int past=0;D[0]=1;F[8]=0;
  for(int j=0;j<8;j++){past|=1<<o[j];D[j+1]=sub[past];F[7-j]=F[8-j]|(1<<o[7-j]);}
  array<const L*,9> G;rec(8,{32767},G);return;
 }
 for(int a=0;a<min(4,n+1);a++)if(cnt[a]<2){
  o[i]=a;cnt[a]++;orders(i+1,max(n,a+1),cnt);cnt[a]--;
 }
}
int main(int argc,char**argv){
 ok=fopen(argv[1],"wb");todo=fopen(argv[2],"wb");assert(ok&&todo);
 for(int p=0;p<16;p++)for(int h=0;h<16;h++){
  if((p&h)==h)sub[p]|=1<<h;if((p&h)==p)has_[p]|=1<<h;
  if((p|h)==15&&h!=15)live_[p]|=1<<h;
 }
 for(int c:{1,2,4,8})for(int H=1;H<=32767;H++)im[c][H]=im[c][H&(H-1)]|(1<<(__builtin_ctz(H)|c));
 int cnt[4]={};orders(0,0,cnt);fclose(ok);fclose(todo);assert(total==111869&&hard==4358);
}
'''

def members(S):
    while S:
        b = S & -S
        yield b.bit_length()-1
        S -= b

@lru_cache(None)
def formulas(gens):
    meets = set()
    for x in gens:
        meets |= {x} | {x & y for y in meets}
    joins = set()
    for x in meets:
        joins |= {x} | {x | y for y in joins}
    return sorted(joins)

@lru_cache(None)
def order_info(o):
    p, f = [0], [0]*9
    for i in range(8):
        p.append(p[-1] | (1 << o[i]))
        f[7-i] = f[8-i] | (1 << o[7-i])
    D = [sum(1 << h for h in range(16) if h & ~a == 0) for a in p]
    return D, f

def nodes(o, K):
    # (stage, destination color, future, post set, post domain, raw entry set)
    D, f = order_info(o)
    V = []
    for i in range(9):
        generators = tuple(sorted({x & D[i] for x in (32767,)+K[i:]}))
        for w in formulas(generators):
            V.append((2*i,0,f[i],w,D[i],w))
        if i < 8:
            c = 1 << o[i]
            w = sum(1 << h for h in {m|c for m in members(K[i])})
            domain = sum(1 << h for h in members(D[i+1]) if h & c)
            V.append((2*i+1,c,f[i+1],w,domain,K[i]))
    return V

def synth(V):
    # Selection variables denote a SET of representatives. Bit labels are
    # assigned only after solving. Each implication asks for a representative
    # at the successor dominating the UPDATED source representative.
    n = len(V)
    reps, covers, nv, clauses = [], [], 0, []
    for s,c,f,w,d,e in V:
        R = {}
        for h in members(w & d):
            if (h|f)==15 and h!=15:
                nv += 1
                R[h] = nv
        reps.append(R)
        covers.append([tuple(a for z,a in R.items() if z & y == y) for y in range(16)])
        clauses.extend((-a,-b,-c_) for a,b,c_ in combinations(R.values(),3))
    start = next(i for i,v in enumerate(V) if v[0]==0 and v[3]&1)
    clauses.append((reps[start][0],))
    for t,(s,_,_,_,_,_) in enumerate(V):
        for u,(j,c,f,w,_,entry) in enumerate(V):
            if j<s or (j==s and c) or t==u:
                continue
            for x,a in reps[t].items():
                y = x|c
                if entry & (1<<x) and (y|f)==15:
                    clauses.append((-a,)+covers[u][y])
    with Solver(name="g4",bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        pos = set(k for k in solver.get_model() if k>0)
    X = [tuple(h for h,a in R.items() if a in pos) for R in reps]
    assert all(len(z)<=2 for z in X) and X[start]==(0,)
    return bytes(16*((z[0]+1) if z else 0)+((z[1]+1) if len(z)==2 else 0) for z in X)

def replay(o,K,record,stats):
    V = nodes(o,K)
    X = [(v//16-1,v%16-1) for v in record]
    n = len(V)
    assert len(X)==n
    eligible = [[{} for b in range(2)] for t in V]
    for t,(s,_,_,w,d,_) in enumerate(V):
        for b,x in enumerate(X[t]):
            if x<0:
                continue
            assert (1<<x)&d&w
            for u,(j,c,f,z,_,_) in enumerate(V):
                if j<s or (j==s and c):
                    continue
                y = x|c
                if not z & (1<<y):
                    continue
                if y|f != 15:
                    q=0
                else:
                    q=next((k for k,r in enumerate(X[u]) if r>=0 and y & ~r==0),None)
                    assert q is not None, ("no dominating update",t,b,u,x,y)
                eligible[t][b][u]=q
    start=next(i for i,v in enumerate(V) if v[0]==0 and v[3]&1)
    initial=(start,0,0)
    todo,seen=deque([initial]),{initial}
    while todo:
        t,b,h=todo.popleft()
        s,_,f,w,d,_=V[t]
        x=X[t][b]
        assert h!=15 and h|f==15 and x>=0 and h & ~x==0 and w&(1<<h)
        rejected_union=0
        for u,(j,c,g,z,_,entry) in enumerate(V):
            if j<s or (j==s and c):
                continue
            e=entry&d
            q=eligible[t][b].get(u)
            assert (q is not None)==bool(e&(1<<x))
            if q is None:
                assert w & ~e, ("Eve edge omitted",t,b,u)
                if e & ~w == 0:
                    rejected_union |= e
                continue
            k=h|c
            assert k!=15 and z&(1<<k),("full or losing",t,b,h,u)
            stats["transitions"]+=1
            if j==s: stats["same-gap"]+=1
            if k|g!=15:
                stats["retired"]+=1
                continue
            r=X[u][q]
            assert r>=0 and (x|c)&~r==0 and k&~r==0
            state=(u,q,k)
            if state not in seen:
                seen.add(state)
                todo.append(state)
        assert w & ~rejected_union, ("Adam could lack a move",t,b,h)
    stats["live triples"]+=len(seen)
    slots=Counter((t,b) for t,b,h in seen)
    stats["multi-history slots"]+=sum(z>1 for z in slots.values())

with TemporaryDirectory() as td:
    p=Path(td)
    (p/"gen.cc").write_text(native,encoding="ascii")
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O2",str(p/"gen.cc"),"-o",str(p/"gen")],check=True)
    subprocess.run([str(p/"gen"),str(p/"ordinary"),str(p/"hard")],check=True)
    a=sha256((p/"ordinary").read_bytes()).hexdigest()
    assert a=="4894e3acd6ebdd26d4da8c3bce7982a49dfa928ee12703aee70f7ac266b58edb", a
    print("regenerated ordinary controllers match the replayed stream:",107511,a,flush=True)
    keys=(p/"hard").read_bytes()
    missing=[]
    ts=time.monotonic()
    with (p/"dom").open("wb") as out:
        for i,rec in enumerate(iter_unpack("<8B8H",keys)):
            o,K=rec[:8],rec[8:]
            witness=synth(nodes(o,K))
            if witness is None:
                missing.append((o,K))
            else:
                out.write(pack("<8B8HH",*o,*K,len(witness))+witness)
    data=(p/"dom").read_bytes()
    print("domination SAT on 4358 residual keys: SAT",4358-len(missing),"UNSAT",len(missing),
          "seconds",round(time.monotonic()-ts,2),flush=True)
    stats=Counter()
    offset=count=0
    while offset<len(data):
        rec=unpack("<8B8HH",data[offset:offset+26])
        o,K,n=rec[:8],rec[8:16],rec[16]
        record=data[offset+26:offset+26+n]
        try:
            replay(o,K,record,stats)
        except AssertionError as err:
            print("FIRST REPLAY DISCREPANCY:",tuple(a+1 for a in o),tuple(map(hex,K)),err)
            raise
        count+=1
        offset+=26+n
    assert offset==len(data) and count==4358-len(missing)
    print("separately decoded and replayed domination records:",count,dict(stats))
    print("domination archive bytes",len(data),"sha256",sha256(data).hexdigest())
    print("total certified",107511+count,"out of",111869)
    if missing:
        o,K=missing[0]
        print("first unresolved (not an arena):",''.join(str(a+1) for a in o),','.join(f'{k:04x}' for k in K))
        print("unresolved key SHA256",sha256(b''.join(pack("<8B8H",*o,*K) for o,K in missing)).hexdigest())
```
