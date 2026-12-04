```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess, shutil, hashlib, base64, zlib
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Glucose4, Minisat22

# Full-slot branch: precompute exact order-feasible common-red sides.
# At a red root pair, the side has no red triangle. If it has eleven
# vertices, catalogue its entire graph, not just its density or degrees.
# This is a projection (different sides need not use compatible orders).
start=monotonic()
source=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdint>
#include <vector>
#include <map>
#include <string>
using namespace std;
using U=unsigned long long;
int N[12],I[12][2048],ni[12]; U nodes[12],accepted[12];
map<string,vector<array<int,11>>> reps;
inline int pc(int s){return __builtin_popcount((unsigned)s);}
inline int lo(int s){return __builtin_ctz((unsigned)s);}
string inv(const array<int,11>& g, array<int,11>& colors){
    array<int,11> c={},k,o;
    for(int t=0;t<11;t++){
        array<pair<int,U>,11> v;
        for(int i=0;i<11;i++){
            U h=0;
            for(int j=0;j<11;j++)if(g[i]>>j&1)h+=1ULL<<(4*c[j]);
            v[i]={c[i],h}; o[i]=i;
        }
        sort(o.begin(),o.end(),[&](int a,int b){return v[a]<v[b];});
        int h=0;
        for(int j=0;j<11;j++){if(j&&v[o[j]]!=v[o[j-1]])h++; k[o[j]]=h;}
        if(k==c){colors=c;string s;
            for(int j:o){s.push_back(char(v[j].first));U x=v[j].second;
                for(int k=0;k<6;k++){s.push_back(char(x&255));x>>=8;}}
            return s;
        }
        c=k;
    }
    __builtin_abort();
}
bool iso(const array<int,11>& a,const array<int,11>& b,
         const array<int,11>& ca,const array<int,11>& cb,int used,int image,int *f){
    if(used==2047)return true;
    int x=-1,best=12,opts=0;
    for(int i=0;i<11;i++)if(!(used>>i&1)){
        int opts0=0;
        for(int j=0;j<11;j++)if(!(image>>j&1)&&ca[i]==cb[j]){
            bool ok=true;
            for(int u=used;u;u&=u-1){int v=lo(u);
                if(((a[i]>>v)^(b[j]>>f[v]))&1){ok=false;break;}}
            if(ok)opts0|=1<<j;
        }
        int k=pc(opts0);if(!k)return false;
        if(k<best){best=k;x=i;opts=opts0;}
    }
    for(int v=opts;v;v&=v-1){int y=lo(v);f[x]=y;
        if(iso(a,b,ca,cb,used|(1<<x),image|(1<<y),f))return true;}
    return false;
}
void record(){
    array<int,11>a,ca,cb; copy(N,N+11,a.begin());
    string s=inv(a,ca);auto &bb=reps[s];
    for(const auto& b:bb){inv(b,cb);int f[11];
        if(iso(a,b,ca,cb,0,0,f))return;}
    bb.push_back(a);
}
void dfs(int n,int seen,int dead,int ec){
    nodes[n]++;
    if(n==11){record();return;}
    int all=(1<<n)-1,over=0;
    for(int i=0;i<n;i++)if(pc(N[i])==5)over|=1<<i;
    for(int k=0;k<ni[n];k++){
        int r=I[n][k],hits=all^r,deg=pc(r),ne=ec+deg;
        if(deg>5||(r&over))continue;
        if(n>=5&&ne<(n-3)*(n-4)/2)continue;
        // A dead hit other than the first blue hit closes a,f,b,e,c,d.
        if(dead & (hits&(hits-1)))continue;
        int s=seen&hits,kill=0;
        if(s)kill=hits&((1<<(31-__builtin_clz((unsigned)s)))-1);
        for(int z=r;z;z&=z-1)N[lo(z)]|=1<<n;
        N[n]=r;
        if(n<10){
            int &m=ni[n+1];m=0;
            for(int j=0;j<ni[n];j++){int x=I[n][j];I[n+1][m++]=x;
                if(!(r&x)&&pc(x)<5)I[n+1][m++]=x|(1<<n);}
        }
        dfs(n+1,seen|hits,dead|kill,ne);
        for(int z=r;z;z&=z-1)N[lo(z)]^=1<<n;
        N[n]=0;
    }
}
int main(){
    ni[0]=1;dfs(0,0,0,0);
    for(int i=0;i<=11;i++)printf("%llu ",nodes[i]);
    puts("");
    for(auto &b:reps)for(auto &a:b.second){
        U x=0;int k=0;
        for(int i=0;i<11;i++)for(int j=i+1;j<11;j++,k++)
            if(a[i]>>j&1)x|=1ULL<<k;
        printf("%llx\n",x);
    }
}
'''
with TemporaryDirectory() as td:
    src=Path(td)/'side.cc'
    exe=Path(td)/'side'
    src.write_text(source)
    compiler=shutil.which('c++') or shutil.which('g++') or shutil.which('clang++')
    if not compiler:
        print('No C++ compiler for the exact side enumerator');raise SystemExit
    subprocess.run([compiler,'-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
    data=subprocess.check_output([str(exe)],timeout=150).splitlines()
counts=list(map(int,data[0].split()))
reps=sorted(int(s,16) for s in data[1:])
buf=b''.join(z.to_bytes(7,'little') for z in reps)
print('ordered triangle-free AP6-free counts n=0..11',counts,
      '11-side isomorphism classes',len(reps),'red-edge histogram',dict(Counter(z.bit_count() for z in reps)),
      'catalogue SHA256',hashlib.sha256(buf).hexdigest(),'elapsed',round(monotonic()-start,1),flush=True)
if len(buf)<12000:print('catalogue 7-byte little-endian sorted representatives (zlib/base85)',
                         base64.b85encode(zlib.compress(buf,9)).decode(),flush=True)

V=tuple(range(25));pairs=tuple(combinations(V,2))
def ab(a,b):return (a,b) if a<b else (b,a)
perms=list(permutations(range(4)))
maps=[[sum(1<<q[i] for i in range(4) if m>>i&1) for m in range(16)] for q in perms]
T=[]
for sizes in [(4,4,4,4),(4,4,4,3),(4,4,4,2),(4,4,3,3)]:
    sing=tuple(1<<i for i in range(4) for _ in range(sizes[i]))
    heavy=[m for m in range(1,16) if m.bit_count()>1];S=set()
    for h in combinations_with_replacement(heavy,21-len(sing)):
        if all(sum(m>>i&1 for m in h)==7-sizes[i] for i in range(4)):
            S.add(min(tuple(sorted(z[x] for x in sing+h)) for z in maps))
    T.extend(sorted(S))
catalog={tuple(sorted(z[m] for m in seq)):t for t,seq in enumerate(T) for z in maps}
s11=tuple(combinations(range(11),2))
G=[]
for mask in reps:
    R=[0]*11
    for i,(a,b) in enumerate(s11):
        if mask>>i&1:R[a]|=1<<b;R[b]|=1<<a
    G.append(R)
tables={}
def table(aa,bb,dd):
    key=(aa,bb,dd)
    if key in tables:return tables[key]
    # Two remaining named roots have a red edge. Groups in order:
    # blue to the first only, to the second only, or to both. Only
    # list variable cells; within either singleton class all edges blue.
    cls=[0]*aa+[1]*bb+[2]*dd
    positions=[ij for ij in combinations(range(9),2) if cls[ij[0]]!=cls[ij[1]] or cls[ij[0]]==2]
    rows=set()
    for R in G:
        for i in range(11):
            for j in range(11):
                if not R[i]>>j&1:continue
                A=[v for v in range(11) if v!=i and R[j]>>v&1]
                B=[v for v in range(11) if v!=j and R[i]>>v&1]
                D=[v for v in range(11) if v not in (i,j) and v not in A and v not in B]
                if (len(A),len(B),len(D))!=key:continue
                for a,b,d in product(permutations(A),permutations(B),permutations(D)):
                    q=a+b+d
                    rows.add(sum(1<<h for h,(x,y) in enumerate(positions) if not R[q[x]]>>q[y]&1))
    tables[key]=(positions,rows)
    print('11-side group sizes',key,'variable cells',len(positions),'allowed blue masks',len(rows),flush=True)
    return positions,rows

def build(t):
    M=(0,)*4+T[t]
    p=IDPool();B={e:p.id() for e in pairs};F=p.id();C=[[-F]]
    def add(*xs):
        if -F not in xs:C.append([x for x in xs if x!=F])
    def am(xs,k):
        k-=xs.count(-F);xs=[x for x in xs if abs(x)!=F]
        if k<0:C.append([])
        elif k<len(xs):C.extend(CardEnc.atmost(xs,bound=k,vpool=p).clauses)
    def exact(xs,k):am(xs,k);am([-x for x in xs],len(xs)-k)
    cache={}
    def OR(xs):
        xs=tuple(sorted(set(x for x in xs if x!=F)))
        if not xs:return F
        if -F in xs:return -F
        if len(xs)==1:return xs[0]
        if xs not in cache:
            z=p.id();C.append([-z,*xs]);C.extend([[z,-x] for x in xs]);cache[xs]=z
        return cache[xs]
    def AND(xs):return -OR([-x for x in xs])
    def allow(xs,rows):
        memo={}
        def rec(j,ls):
            if not ls:return F
            if j==len(xs):return -F
            a=rec(j+1,[u for u in ls if not u>>j&1]);b=rec(j+1,[u for u in ls if u>>j&1])
            if a==b:return a
            k=(j,a,b)
            if k not in memo:
                z=p.id();add(-z,xs[j],a);add(-z,-xs[j],b);memo[k]=z
            return memo[k]
        return rec(0,rows)
    X={}
    for (a,b),x in B.items():
        fixed=None
        if a<4:fixed=b>=4 and bool(M[b]>>a&1)
        elif M[a]==M[b] and M[a].bit_count()==1:fixed=True
        X[a,b]=x if fixed is None else (-F if fixed else F)
        if fixed is not None:add(x if fixed else -x)
    extra=[[F]*5 for _ in range(4)]+[[p.id() for _ in range(5)] for v in range(4,25)]
    for v in range(4,25):
        exact([X[ab(v,u)] for u in V if u!=v]+[-x for x in extra[v]],12)
        for a,b in zip(extra[v],extra[v][1:]):add(-b,a)
    exact(sum(extra[4:],[]),5)
    for sz,sgn in [(5,1),(6,-1)]:
        for q in combinations(V,sz):add(*(sgn*X[e] for e in combinations(q,2)))
    for a in range(4,24):
        b=a+1
        if M[a]!=M[b]:continue
        eq=-F
        for x,y in list(zip(extra[a],extra[b]))+[(X[ab(a,v)],X[ab(b,v)]) for v in V if v not in (a,b)]:
            if x!=y:add(-eq,-x,y);eq=AND([eq,OR([-x,y]),OR([x,-y])])
    sides=[]
    for a,b in combinations(range(4),2):
        groups=[[v for v in range(4,25) if M[v]==m] for m in [1<<a,1<<b,(1<<a)|(1<<b)]]
        flat=sum(groups,[]);side=(a,b,*flat);sides.append(side)
        for v in side:am([-X[ab(u,v)] for u in side if u!=v],5)
        am([X[e] for e in (ab(i,j) for i,j in combinations(side,2))],4*len(side)-10)
        if len(side)>=11:
            for z in combinations(flat,9):
                gr=[[v for v in g if v in z] for g in groups]
                pp,rows=table(*map(len,gr));seq=sum(gr,[])
                add(allow([X[ab(seq[i],seq[j])] for i,j in pp],rows))
    for v in range(4,25):
        if M[v].bit_count()!=1:continue
        bit=M[v]
        fixed={w for w in V if w!=v and X[ab(v,w)]==-F}
        oth=[w for w in V if w!=v and abs(X[ab(v,w)])!=F]
        rows=[]
        for jj in combinations(range(len(oth)),7-len(fixed)):
            nb=fixed|{oth[j] for j in jj}
            if any(v in s and sum(u not in nb for u in s if u!=v)>5 for s in sides):continue
            s=tuple(sorted([bit]+[(M[w]&~bit)|(bit if w in nb else 0) for w in range(4,25) if w!=v]))
            if catalog.get(s,-1)>=t:rows.append(sum(1<<j for j in jj))
        add(extra[v][0],allow([X[ab(v,w)] for w in oth],rows))
    # Monotone cardinality bits for number of irregulars; these branch
    # units are disjoint and collectively exhaustive.
    h=[-F]+[F]*6
    for ex in extra[4:]:h=[-F]+[OR([h[k],AND([ex[0],h[k-1]])]) for k in range(1,7)]
    return C,B,h

for t in (9,8,7,4,3):
    if monotonic()-start>252:break
    C,B,h=build(t)
    keys=tuple(range(1,6))
    units={k:[h[k],-h[k+1]] for k in keys}
    before=monotonic()
    with Glucose4(bootstrap_with=C,with_proof=True) as ss, Minisat22(bootstrap_with=C) as ck:
        stat=Counter()
        for lim in (2500,10000,50000):
            for k in keys:
                if not ss.propagate(assumptions=units[k])[0]:continue
                ss.conf_budget(lim);r=ss.solve_limited(assumptions=units[k]);stat[str(r)]+=1
                if r:
                    m=set(ss.get_model());R={e for e,x in B.items() if x not in m}
                    K=sum(all(e in R for e in combinations(q,2)) for q in combinations(V,5))
                    A=sum(not R.intersection(((a,f),(b,f),(b,e),(c,e),(c,d)))
                          for a,b,c,d,e,f in combinations(V,6))
                    mask=sum(1<<i for i,e in enumerate(pairs) if e in R)
                    print('side-compatible only',t,k,hex(mask),'label-order K5/AP6',K,A,flush=True)
                    assert len(R)==210 and K==0
                    if not A:raise SystemExit
                if monotonic()-before>16:break
            if monotonic()-before>16:break
        n=0;digest=hashlib.sha256();left=list(keys)
        for line in ss.get_proof() or []:
            if line.startswith('d'):continue
            c=list(map(int,line.split()));assert c.pop()==0
            if ck.propagate(assumptions=[-x for x in c])[0]:continue
            ck.add_clause(c);n+=1;digest.update((' '.join(map(str,c))+' 0\n').encode())
            if n%1000==0:
                left=[k for k in left if ck.propagate(assumptions=units[k])[0]]
                if not left or monotonic()-before>34:break
        left=[k for k in left if ck.propagate(assumptions=units[k])[0]]
        print('210 full, minimum',t,'checked UNSAT irregular counts',sorted(set(keys)-set(left)),
              'unclosed',left,'RUP',n,digest.hexdigest(),'solver',dict(stat),
              'elapsed',round(monotonic()-start,1),flush=True)
```
