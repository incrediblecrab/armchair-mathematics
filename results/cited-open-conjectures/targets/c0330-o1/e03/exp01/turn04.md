```python
from itertools import product, combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

def bits(z):
    while z:
        a = z & -z
        yield a.bit_length()-1
        z -= a

def templates(d):
    r = 10-d
    for inner in range(1+(r==2)):
        for ns in product(range(d+1), repeat=1<<r):
            if sum(ns)<4: continue
            H = [0]*r
            if inner: H[:2] = [2,1]
            for t,n in enumerate(ns):
                for _ in range(n):
                    for i in bits(t): H[i] |= 1<<len(H)
                    H.append(t)
            w = len(H)
            h = sum(z.bit_count() for z in H)//2
            if max(z.bit_count() for z in H)>d or d*(d+1)//2+r*d//2+h<46: continue
            edges = [(1<<i)|(1<<j) for i in range(w) for j in bits(H[i]) if j>i]
            covers, enc = [], []
            for C in combinations(range(w),r):
                z = sum(1<<i for i in C)
                if not all(z&e for e in edges): continue
                covers.append(z)
                if r==2 and not (H[C[0]]>>C[1]&1) and (H[C[0]]|H[C[1]]).bit_count()<=2:
                    continue
                for p in ((C,C[::-1]) if r==2 else (C,)):
                    cnt = [0]*(1<<r)
                    for j in range(w):
                        if not z>>j&1:
                            cnt[sum((H[j]>>i&1)<<k for k,i in enumerate(p))] += 1
                    enc.append((int(r==2 and bool(H[p[0]]>>p[1]&1)),tuple(cnt)))
            if enc and (inner,ns)==min(enc):
                yield H,covers,h

@lru_cache(None)
def signatures(opts,lo,hi,r):
    return [(p,len(p),tuple(sum(t>>i&1 for t in p) for i in range(r)))
            for k in range(lo,hi+1) for p in combinations_with_replacement(opts,k)]

def profiles(d,H,covers,h):
    r=10-d
    groups=[]
    for j in [*range(r,len(H)),-1]:
        bit=1<<j if j>=0 else 0
        opts=tuple(t for t in range(1<<r) if any(not((bit|t)&~c) for c in covers))
        groups.append((bit,H[j] if j>=0 else -1,opts,int(j>=0 and not H[j]),d-(H[j].bit_count() if j>=0 else 0)))
    def rec(j,left,cap,prev,rows):
        if j==len(groups):
            if left or any(x==d for x in cap): return
            q=sum(t.bit_count() for t in rows)
            b=d*(d+1)//2+q+h-46
            if 2*b>=q: yield rows,b
            return
        bit,typ,opts,lo,hi=groups[j]
        if not bit: lo=left
        same=j+1<len(groups) and typ==groups[j+1][1]
        for pat,k,used in signatures(opts,lo,min(hi,left),r):
            if pat>=prev and all(u<=c for u,c in zip(used,cap)):
                yield from rec(j+1,left-k,tuple(c-u for c,u in zip(cap,used)),
                               pat if same else (),rows+[bit|t for t in pat])
    yield from rec(0,d,tuple(d-H[i].bit_count() for i in range(r)),(),[])

def w_screen(d,H,rows,b):
    s=len(H)-(10-d)
    rd=[t.bit_count() for t in rows]
    for u in range(len(H)):
        for v in bits(H[u]):
            if v<=u: continue
            uv=(1<<u)|(1<<v)
            t=s-(len(H)-(H[u]|H[v]|uv).bit_count())
            if t<=1: continue
            allowed=sorted((rd[i] for i in range(d) if not rows[i]&uv),reverse=True)
            if (len(allowed)<t or t*(t-1)//2>b or
                sum(rd)+sum(max(0,t-1-k) for k in allowed[:t])>2*b):
                return False
    return True

src=r"""
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
U bit(int i){return U(1)<<i;}
int pc(U x){return __builtin_popcountll(x);}
int ix(U x){return __builtin_ctzll(x);}
int posbit[6][6],aa[7],good[32768];
vector<int> paths;
unordered_map<int,vector<int>> memo;
void init(){
    int k=0;
    for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)
        posbit[i][j]=posbit[j][i]=1<<k++;
    for(int q=0;q<=6;q++)for(int i=0;i<q;i++)for(int j=0;j<i;j++)aa[q]|=posbit[i][j];
    int p[]={0,1,2,3,4,5};
    do{
        if(p[0]>p[5])continue;
        int m=0;
        for(int i=1;i<6;i++)m|=posbit[p[i-1]][p[i]];
        paths.push_back(m);
    }while(next_permutation(p,p+6));
    for(int m=0;m<32768;m++)for(int p:paths)if(!(p&m)){good[m]=p;break;}
}
const vector<int>& ways(int ban,int q,int req){
    int key=ban+(q<<15)+((req?ix(req)+1:0)<<18);
    auto it=memo.find(key);if(it!=memo.end())return it->second;
    vector<int> z;
    for(int p:paths)if(!(p&ban) && (!req || (p&req)))z.push_back(p&aa[q]&~req);
    sort(z.begin(),z.end(),[](int a,int b){return pc(a)!=pc(b)?pc(a)<pc(b):a<b;});
    z.erase(unique(z.begin(),z.end()),z.end());
    vector<int> small;
    for(int m:z){
        bool skip=false;
        for(int t:small)if((t&m)==t){skip=true;break;}
        if(!skip)small.push_back(m);
    }
    return memo.emplace(key,move(small)).first->second;
}
struct Search{
    int d,w,b,n,x,amin,u,v,I,mode;
    U model,rows[10]{},H[24]{},inc[10]{},edge[24][24]{},clq[512]{},freebit;
    int fixed[24]{},adj[24]{},rd[10]{};
    unordered_set<U> masks;
    vector<int> witness;
    U needWitness;
    bool budget(U m){
        int l=b-pc(m);
        if(l<0)return false;
        int deficit=0;
        for(int i=0;i<d;i++)deficit+=max(0,rd[i]-pc(inc[i]&m));
        return deficit<=2*l;
    }
    void input(){
        cin>>w>>b>>mode>>u>>v>>model;
        n=d+1+w;x=d;amin=(1<<d)-1;
        assert(n<24 && n>=15);
        for(int i=0;i<w;i++)cin>>H[i];
        for(int i=0;i<d;i++)cin>>rows[i];
        auto add=[&](int i,int j){fixed[i]|=1<<j;fixed[j]|=1<<i;};
        int k=0;
        for(int i=0;i<d;i++){
            rd[i]=pc(rows[i]);add(i,x);
            for(U z=rows[i];z;z&=z-1)add(i,d+1+ix(z));
            for(int j=i+1;j<d;j++){
                edge[i][j]=edge[j][i]=bit(k++);
                inc[i]|=edge[i][j];inc[j]|=edge[i][j];
            }
        }
        for(int i=0;i<w;i++)for(int j=0;j<i;j++)if(H[i]&bit(j))add(i+d+1,j+d+1);
        for(int z=1;z<=amin;z++){
            int t=z&(z-1),i=ix(z);clq[z]=clq[t];
            for(int a=t;a;a&=a-1)clq[z]|=edge[i][ix(a)];
        }
    }
    bool pathset(int S){
        int a[6],k=0,q=pc(S&amin),ban=0,req=0;
        U trans[15]{};
        U base=(clq[I&amin]^clq[S&amin])&~freebit;
        if(!mode && !budget(base))return false;
        for(int z=S;z;z&=z-1)a[k++]=ix(z);
        assert(k==6);
        for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
            int t=posbit[i][j];
            if(adj[a[i]]&bit(a[j]))ban|=t;
            if((a[i]==u && a[j]==v)||(a[i]==v && a[j]==u))req=t;
            trans[ix(t)]=edge[a[i]][a[j]]&~freebit;
        }
        if(!good[ban])return false;
        if(mode){
            // After proving absence in F, every repaired copy necessarily uses e.
            U m=base;
            int p=good[ban];
            for(int t=p;t;t&=t-1)m|=trans[ix(t)];
            assert((m&model)==m);
            needWitness=m;
            witness={((1<<n)-1)^I,S,p};
            return true;
        }
        for(int t:ways(ban,q,req)){
            U m=base;
            for(int z=t;z;z&=z-1)m|=trans[ix(z)];
            if(budget(m))masks.insert(m);
            if(!m)return true;
        }
        return false;
    }
    bool pad(int S,int rest,int need){
        if(!need)return pathset(S);
        while(pc(rest)>=need){
            int low=rest&-rest;rest-=low;
            if(pad(S|low,rest,need-1))return true;
        }
        return false;
    }
    bool run(int u0,int v0){
        u=u0;v=v0;
        freebit=u<0?0:edge[u][v];
        copy(fixed,fixed+n,adj);
        if(mode)for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)if(!(model&edge[i][j])){
            adj[i]|=1<<j;adj[j]|=1<<i;
        }
        int ends=0;
        if(u>=0){ends=(1<<u)|(1<<v);adj[u]&=~(1<<v);adj[v]&=~(1<<u);}
        int all=(1<<n)-1;
        for(int O=31;O<=all;){
            I=all^O;
            int low=O&-O,next=O+low;
            O=next+(((next^O)/low)>>2);
            if(ends&~I)continue;
            int S=0;
            for(int z=I;z && pc(S)<=6;z&=z-1){
                int i=ix(z),a=adj[i]&I;
                if(a)S|=a|(1<<i);
            }
            if(pc(S)>6)continue;
            int rest=I^S;
            if(mode){
                while(pc(S)<6){S|=rest&-rest;rest&=rest-1;}
                if(pathset(S))return true;
            }else if(pad(S,rest,6-pc(S)))return true;
        }
        return false;
    }
    void solve(){
        if(!mode){
            run(u,v);
            vector<U> out;
            for(U m:masks){
                bool ok=true;
                if(m)for(U t=(m-1)&m;;t=(t-1)&m){
                    if(masks.count(t)){ok=false;break;}if(!t)break;
                }
                if(ok)out.push_back(m);
            }
            sort(out.begin(),out.end());
            cout<<"M";
            for(U m:out)cout<<" "<<m;
        }else{
            if(run(-1,-1)){cout<<"O "<<needWitness;return;}
            vector<int> cert;
            auto test=[&](int i,int j){
                if(!run(i,j)){cout<<"E "<<i<<" "<<j;return false;}
                cert.insert(cert.end(),{i,j,witness[0],witness[1],witness[2]});return true;
            };
            for(int i=0;i<d;i++)if(!test(x,i))return;
            for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
                if(j!=x && ((fixed[i]&bit(j))||(edge[i][j] && !(model&edge[i][j]))))
                    if(!test(i,j))return;
            cout<<"Y";
            for(int t:cert)cout<<" "<<t;
        }
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);init();
    while(true){
        Search z;if(!(cin>>z.d))break;
        z.input();z.solve();cout<<endl;
    }
}
"""

def exact(proc,d,H,rows,b,stats):
    w=len(H)
    def ask(mode,u,v,m):
        print(d,w,b,mode,u,v,m,*H,*rows,file=proc.stdin,flush=True)
        a=proc.stdout.readline().split()
        assert a, "oracle exited"
        return a[0],list(map(int,a[1:]))
    pairs=list(combinations(range(d),2))
    pool=IDPool(start_from=len(pairs)+1)
    cnf=CardEnc.atmost(list(range(1,len(pairs)+1)),b,vpool=pool,encoding=EncType.seqcounter).clauses
    for i,r in enumerate(rows):
        cnf.extend(CardEnc.atleast([j+1 for j,e in enumerate(pairs) if i in e],
                                  r.bit_count(),vpool=pool,encoding=EncType.seqcounter).clauses)
    syms={}
    original=0
    repairs=set()
    with Solver(name="g4",bootstrap_with=cnf) as sol:
        while sol.solve():
            stats["models checked"]+=1
            m=sum(1<<(i-1) for i in sol.get_model() if 1<=i<=len(pairs))
            tag,data=ask(1,-1,-1,m)
            if tag=="Y":
                n=d+w+1
                F=[set() for _ in range(n)]
                def add(i,j): F[i].add(j);F[j].add(i)
                for j,(a,b1) in enumerate(pairs):
                    if not m>>j&1: add(a,b1)
                for i,t in enumerate(rows):
                    add(i,d)
                    for j in bits(t): add(i,d+1+j)
                for i,t in enumerate(H):
                    for j in bits(t):
                        if j>i: add(d+1+i,d+1+j)
                D=sum(map(len,F))//2
                assert D>=46 and max(map(len,F))==d and min(map(len,F))>=1
                assert len(data)==5*D
                print("CANDIDATE",n,n-11,D,"F adjacency",[sorted(t) for t in F],
                      "repair witnesses (i,j,outsider mask,path vertex mask,path edges in lex pair order on sorted six)",
                      [data[j:j+5] for j in range(0,len(data),5)],flush=True)
                return True
            if tag=="O":
                original+=1
                assert original<=4
                if original<4:
                    ms=data
                else:
                    t,ms=ask(0,-1,-1,0)
                    assert t=="M" and any(v&m==v for v in ms)
                for v in ms: sol.add_clause([-(i+1) for i in bits(v)])
                stats["original target found"]+=1
                continue
            assert tag=="E" and tuple(data) not in repairs
            repairs.add(tuple(data))
            t,ms=ask(0,*data,0)
            assert t=="M" and not any(v&m==v for v in ms)
            clause=[]
            if max(data)<d:
                clause.append(1+pairs.index(tuple(sorted(data))))
            for v in ms:
                if v not in syms:
                    es=[1+i for i in bits(v)]
                    assert es
                    if len(es)==1: syms[v]=es[0]
                    else:
                        a=pool.id()
                        for e in es: sol.add_clause([-a,e])
                        syms[v]=a
                clause.append(syms[v])
            sol.add_clause(clause)
            stats["failed repairs used as cuts"]+=1
    return False

with TemporaryDirectory() as td:
    path=Path(td)
    (path/"run.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17",str(path/"run.cpp"),"-o",str(path/"run")],check=True)
    proc=subprocess.Popen([str(path/"run")],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    try:
        for d in (9,8):
            stat=Counter(); byorder=Counter()
            for H,c,h in templates(d):
                for rows,b in profiles(d,H,c,h):
                    stat["raw"]+=1
                    if not w_screen(d,H,rows,b): continue
                    stat["screen passed"]+=1
                    if exact(proc,d,H,rows,b,stat): stat["survivors"]+=1
                    else: byorder[d+len(H)+1]+=1
                    if stat["screen passed"]%50==0:
                        print("progress",d,dict(stat),flush=True)
            print("FINISHED",d,dict(stat),"excluded profiles by n",sorted(byorder.items()),flush=True)
    finally:
        proc.stdin.close()
        assert proc.wait()==0
```
