```python
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import lru_cache
from itertools import combinations
from collections import Counter, deque
from hashlib import sha256
from struct import pack, unpack, iter_unpack
from pysat.solvers import Solver
import shutil, subprocess, time, zlib, base64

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
    return tuple(sorted(joins))

@lru_cache(None)
def order_info(o):
    p, f = [0], [0]*9
    for i in range(8):
        p.append(p[-1] | (1 << o[i]))
        f[7-i] = f[8-i] | (1 << o[7-i])
    D = [sum(1 << h for h in range(16) if h & ~a == 0) for a in p]
    return D, f

def nodes(o, K):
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

def dominating(V):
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

def ordinary(V):
    # R[t,b,h] overapproximates the LIVE histories. Eligibility depends
    # only on a selected witness. Q[t,b,u] is shared by every h.
    n=len(V)
    clauses=[]
    nv=0
    def var():
        nonlocal nv
        nv+=1
        return nv
    R=[]; X=[]; possible=1
    for s,c,f,w,d,e in V:
        if c:
            hit=sum(1<<k for k in {h|c for h in members(possible&e)})
            possible |= hit
        else:
            hit=possible
        hs=[h for h in members(hit&w) if h!=15 and (h|f)==15]
        # W is downward closed within its post domain. A larger witness
        # only removes eligible edges; keep inclusion-maximal witnesses.
        xs=[x for x in members(w&d) if all(y==x or x&~y for y in members(w&d))]
        R.append([{h:var() for h in hs} for b in range(2)])
        X.append([{x:var() for x in xs} if hs else {} for b in range(2)])
        if hs:
            assert xs
            for choices in X[-1]:
                clauses.append(list(choices.values()))
    start=next(i for i,v in enumerate(V) if v[0]==0 and v[3]&1)
    clauses.append([R[start][0][0]])
    delta={}
    for t,(s,_,_,_,_,_) in enumerate(V):
        for b in range(2):
            guards={}
            for u,(j,c,f,w,_,entry) in enumerate(V):
                if j<s or (j==s and c) or t==u:
                    continue
                choices=tuple(a for x,a in X[t][b].items() if entry&(1<<x))
                if not choices:
                    continue
                if choices not in guards:
                    if len(choices)==len(X[t][b]):
                        guards[choices]=[]
                    elif len(choices)==1:
                        guards[choices]=[-choices[0]]
                    else:
                        g=var()
                        for a in choices:
                            clauses.append([-a,g])
                        guards[choices]=[-g]
                guard=guards[choices]
                for h,r in R[t][b].items():
                    k=h|c
                    prefix=guard+[-r]
                    if k==15 or not w&(1<<k):
                        clauses.append(prefix)
                    elif (k|f)==15:
                        if k not in R[u][0]:
                            raise AssertionError(("prefix reachability bound",t,h,u,k))
                        edge=(t,b,u)
                        if edge not in delta:
                            delta[edge]=var()
                        q=delta[edge]
                        clauses.append(prefix+[q,R[u][0][k]])
                        clauses.append(prefix+[-q,R[u][1][k]])
    with Solver(name="g4",bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        pos={a for a in solver.get_model() if a>0}
    def name(t,b):
        return next((x+1 for x,a in X[t][b].items() if a in pos),0)
    witnesses=bytes(16*name(t,0)+name(t,1) for t in range(n))
    table=bytearray((2*n*n+7)//8)
    for t in range(n):
        for b in range(2):
            for u in range(n):
                q=b if t==u else int(delta.get((t,b,u),0) in pos)
                k=(2*t+b)*n+u
                table[k//8] |= q<<(k%8)
    return witnesses+table

def replay_table(o,K,record,stats):
    V=nodes(o,K)
    n=len(V)
    assert len(record)==n+(2*n*n+7)//8
    X=[(v//16-1,v%16-1) for v in record[:n]]
    table=record[n:]
    start=next(i for i,v in enumerate(V) if v[0]==0 and v[3]&1)
    initial=(start,0,0)
    todo,seen=deque([initial]),{initial}
    while todo:
        t,b,h=todo.popleft()
        s,_,f,w,d,_=V[t]
        x=X[t][b]
        assert h!=15 and (h|f)==15 and w&(1<<h) and x>=0 and w&d&(1<<x)
        rejected=0
        for u,(j,c,g,z,_,raw) in enumerate(V):
            if j<s or (j==s and c):
                continue
            e=raw&d
            eligible=bool(z&(1<<(x|c)))
            assert eligible==bool(e&(1<<x))
            if not eligible:
                assert w & ~e,("represented Eve successor omitted",t,b,u)
                if not e & ~w:
                    rejected |= e
                continue
            k=h|c
            assert k!=15 and z&(1<<k),("full or losing",t,b,h,u)
            a=(2*t+b)*n+u
            q=(table[a//8]>>(a%8))&1
            stats["transitions"]+=1
            if j==s: stats["same-gap"]+=1
            if (k|g)!=15:
                stats["retired"]+=1
                continue
            ns=(u,q,k)
            if ns not in seen:
                seen.add(ns);todo.append(ns)
        assert w & ~rejected,("possible Adam deadlock",t,b,h)
    stats["live triples"]+=len(seen)
    stats["multi-history slots"]+=sum(v>1 for v in Counter((t,b) for t,b,h in seen).values())

def matchings(rest):
    if not rest:
        yield ()
    else:
        for j in rest[1:]:
            for q in matchings(tuple(i for i in rest if i not in (rest[0],j))):
                yield ((rest[0],j),)+q

def independent_keys():
    for pairs in matchings(tuple(range(8))):
        o=tuple(next(a for a,p in enumerate(pairs) if i in p) for i in range(8))
        D,_=order_info(o)
        def walk(i,K):
            if not i:
                yield pack("<8B8H",*o,*K)
                return
            G=formulas(tuple(sorted({x&D[i] for x in (32767,)+K})))
            c=1<<o[i-1]
            for t in sorted({sum(1<<h for h in members(D[i-1]) if w&(1<<(h|c))) for w in G}):
                yield from walk(i-1,(t,)+K)
        yield from walk(8,())

with TemporaryDirectory() as td:
    p=Path(td)
    (p/"gen.cc").write_text(native,encoding="ascii")
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O2",str(p/"gen.cc"),"-o",str(p/"gen")],check=True)
    subprocess.run([str(p/"gen"),str(p/"ordinary"),str(p/"hard")],check=True)
    easy=(p/"ordinary").read_bytes()
    assert sha256(easy).hexdigest()=="4894e3acd6ebdd26d4da8c3bce7982a49dfa928ee12703aee70f7ac266b58edb"
    universe=set(independent_keys())
    assert len(universe)==111869
    key_digest=sha256(b"".join(sorted(universe))).hexdigest()
    off=0
    while off<len(easy):
        assert easy[off]==0
        universe.remove(easy[off+1:off+25])
        off+=29+int.from_bytes(easy[off+27:off+29],"little")
    assert off==len(easy) and len(universe)==4358
    residual=[]
    ts=time.monotonic()
    with (p/"dom").open("wb") as out:
        for rec in iter_unpack("<8B8H",(p/"hard").read_bytes()):
            o,K=rec[:8],rec[8:]
            witness=dominating(nodes(o,K))
            if witness is None:
                residual.append((o,K))
            else:
                key=pack("<8B8H",*rec)
                universe.remove(key)
                out.write(key+pack("<H",len(witness))+witness)
    assert sha256((p/"dom").read_bytes()).hexdigest()=="225a390a15151f716bc84baa1ab80ec126617e46a26c58b0d17f5f3a9c8757d4"
    residbytes=b"".join(pack("<8B8H",*o,*K) for o,K in residual)
    assert sha256(residbytes).hexdigest()=="3b7d75a141814f45d28102c2156f34681430916df1fdecb0272c8da05e36e74a"
    assert len(universe)==len(residual)==291
    print("verified keys and previously replayed streams:",107511,4067,"residual",len(residual),
          "sorted universe SHA256",key_digest,flush=True)
    missing=[]
    with (p/"edge-tables").open("wb") as out:
        for i,(o,K) in enumerate(residual):
            record=ordinary(nodes(o,K))
            if record is None:
                missing.append((o,K))
                if len(missing)==1:
                    print("first unsuccessful ordinary SAT:",o,tuple(map(hex,K)),flush=True)
            else:
                out.write(pack("<8B8HI",*o,*K,len(record))+record)
            if i in (0,99,199):
                print("edge-table SAT scanned",i+1,"SAT",i+1-len(missing),flush=True)
    data=(p/"edge-tables").read_bytes()
    off=nr=0
    stats=Counter()
    while off<len(data):
        rec=unpack("<8B8HI",data[off:off+28])
        o,K,n=rec[:8],rec[8:16],rec[-1]
        try:
            replay_table(o,K,data[off+28:off+28+n],stats)
        except AssertionError as err:
            print("FIRST REPLAY DISCREPANCY:",''.join(str(x+1) for x in o),tuple(map(hex,K)),err)
            raise
        universe.remove(data[off:off+24])
        off+=28+n
        nr+=1
    assert off==len(data) and nr+len(missing)==291
    M=b"".join(pack("<8B8H",*o,*K) for o,K in missing)
    assert universe=={M[i:i+24] for i in range(0,len(M),24)}
    print("edge-table records decoded and replayed:",nr,dict(stats))
    print("edge-table archive bytes",len(data),"sha256",sha256(data).hexdigest())
    print("certified ordinary",107511+nr,"dominating",4067,
          "total",111869-len(universe),"unmatched canonical keys",len(universe),
          "SAT and replay seconds",round(time.monotonic()-ts,2))
    if missing:
        print("unresolved keys (zlib/base85, concatenated <8B8H>):",base64.b85encode(zlib.compress(M,9)).decode())
```
