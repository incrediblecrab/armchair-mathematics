```python
from itertools import combinations_with_replacement
from functools import cache
from math import comb, prod
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import base64, shutil, subprocess, zlib

start = monotonic()
pairs = list(combinations_with_replacement(range(2,7),2))

@cache
def benchmark(n,p,q):
    def f(d,t):
        e=d-(d-t)%2
        return (1<<(d-e))*sum(comb(e,j) for j in range((e+t)//2,e+1))
    return max(f(a,p)*f(n-a,q) for a in range(p,n-q+1))

def verify(n,p,q,d,L):
    assert len(L)==len(set(L)) and all(len(x)==4 and all(0<=i<=t for i,t in zip(x,d)) for x in L)
    weight=sum(prod(comb(t,i) for t,i in zip(d,x)) for x in L)
    lo1=lo0=n
    for x,y in combinations_with_replacement(L,2):
        s=[i+j-t for i,j,t in zip(x,y,d)]
        lo1=min(lo1,sum(max(0,v) for v in s))
        lo0=min(lo0,sum(max(0,-v) for v in s))
    def h(a,t):
        e=a-(a-t)%2
        return (1<<(a-e))*sum(comb(e,j) for j in range((e-t)//2+1))
    allsplits=[(a,h(a,p)*h(n-a,q)) for a in range(p,n-q+1)]
    assert lo1>=p and lo0>=q and weight>max(v for _,v in allsplits)==benchmark(n,p,q)
    print("WIN",(n,p,q),d,sorted(L),"weight/min common ones/min common zeros",
          (weight,lo1,lo0),"all physical splits",allsplits,flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using B=vector<uint64_t>;
using X=array<int,4>;
using C=chrono::steady_clock;
int p,q,T,ms,N,G; X d;
long long nodes;
vector<B>A;
vector<int>w,path,win;
vector<X>x;
C::time_point deadline;
struct Timeout{};
void tick(){if(C::now()>=deadline)throw Timeout();}
int pc(uint64_t u){return __builtin_popcountll(u);}
int low(uint64_t u){return __builtin_ctzll(u);}
void add(B&s,int i){s[i>>6]|=1ULL<<(i&63);}
void del(B&s,int i){s[i>>6]&=~(1ULL<<(i&63));}
B both(const B&s,const B&t){B r(G);for(int j=0;j<G;j++)r[j]=s[j]&t[j];return r;}
int first(const B&s){for(int j=0;j<G;j++)if(s[j])return 64*j+low(s[j]);return -1;}
int wt(B const&s){int r=0;for(int j=0;j<G;j++)for(auto u=s[j];u;u&=u-1)r+=w[64*j+low(u)];return r;}
int binom(int a,int b){int r=1;for(int j=1;j<=min(b,a-b);j++)r=int(1LL*r*(a-j+1)/j);return r;}
int code(X z){return ((z[0]*32+z[1])*32+z[2])*32+z[3];}
void graph(){
    vector<pair<int,X>> verts;
    for(int a=0;a<=d[0];a++)for(int b=0;b<=d[1];b++)
    for(int c=0;c<=d[2];c++)for(int e=0;e<=d[3];e++){
        X z{a,b,c,e};int hi=0,lo=0,v=1;
        for(int j=0;j<4;j++){int t=2*z[j]-d[j];hi+=max(0,t);lo+=max(0,-t);v*=binom(d[j],z[j]);}
        if(hi>=p&&lo>=q)verts.emplace_back(-v,z);
    }
    sort(verts.begin(),verts.end());x.clear();w.clear();
    for(auto &v:verts){x.push_back(v.second);w.push_back(-v.first);}
    N=w.size();G=(N+63)/64;A.assign(N,B(G));vector<B>Z(N,B(G));
    // Sum of positive parts = maximum subset sum; similarly for negatives.
    for(int mask=1;mask<16;mask++){
        int h=0;for(int j=0;j<4;j++)if(mask>>j&1)h+=d[j];
        vector<int>rank(N);
        vector<B>le(h+1,B(G));
        for(int i=0;i<N;i++){
            int t=0;for(int j=0;j<4;j++)if(mask>>j&1)t+=x[i][j];
            rank[i]=t;add(le[t],i);
        }
        for(int t=1;t<=h;t++)for(int j=0;j<G;j++)le[t][j]|=le[t-1][j];
        for(int i=0;i<N;i++){
            int l=h-q-rank[i],r=h+p-rank[i]-1;
            if(l>=0)for(int j=0;j<G;j++)Z[i][j]|=le[l][j];
            if(r<h)for(int j=0;j<G;j++)A[i][j]|=~le[r][j];
        }
    }
    for(int i=0;i<N;i++)for(int j=0;j<G;j++)A[i][j]&=Z[i][j];
}
// Colors are independent in A. A charge c for a color covers up to c
// units of each member's weight. A clique spends each charge at most once.
int cover(const B&s,int count,int budget,bool split,B&rest){
    rest=s;B avail(G);
    vector<int>res, group;
    if(split)res=w;
    while(count){
        int v=first(rest);
        if(!split&&w[v]>budget)break;
        int cost=split?res[v]:w[v];
        avail=rest;group.clear();
        for(int j=v/64;j<G;j++)while(avail[j]){
            int i=64*j+low(avail[j]);
            if(split){cost=min(cost,res[i]);group.push_back(i);}
            else{del(rest,i);--count;}
            for(int z=j;z<G;z++)avail[z]&=~A[i][z];
        }
        if(cost>budget)break;
        budget-=cost;
        if(split)for(int i:group)if(!(res[i]-=cost)){del(rest,i);--count;}
    }
    return count;
}
bool dfs(B s,int need){
    if((++nodes&127)==1)tick();
    int base=path.size(),sum=0,n=0,few=N+1,piv=-1;
    for(int j=0;j<G;j++)for(auto u=s[j];u;u&=u-1){
        int i=64*j+low(u),deg=0;
        for(int z=0;z<G&&deg<few;z++)deg+=pc(s[z]&~A[i][z]);
        if(!deg){path.push_back(i);need-=w[i];del(s,i);}
        else{sum+=w[i];++n;if(deg<few){few=deg;piv=i;}}
    }
    if(need<=0){win=path;return true;}
    if(sum<need){path.resize(base);return false;}
    B opt;int m=cover(s,n,need-1,false,opt);
    if(m>few+1){
        m=few+1;
        for(int j=0;j<G;j++)opt[j]=s[j]&~A[piv][j];
        add(opt,piv);
    }
    if(m>=3){
        B alt;int h=cover(s,n,need-1,true,alt);
        if(h<m){m=h;opt.swap(alt);}
    }
    // A maximal clique must include piv or a conflict with piv. For a
    // cover-derived opt, every clique of the target weight must meet opt.
    if(m)for(int j=0;j<G;j++)for(auto u=opt[j];u;u&=u-1){
        int i=64*j+low(u);del(s,i);path.push_back(i);
        if(dfs(both(s,A[i]),need-w[i]))return true;
        path.pop_back();
    }
    path.resize(base);return false;
}
bool solve(){
    B s(G,~0ULL);if(N%64)s.back()=(1ULL<<(N%64))-1;
    unordered_map<int,int>id;
    for(int i=0;i<N;i++)id.emplace(code(x[i]),i);
    vector<vector<int>>orb(N);
    for(int i=0;i<N;i++){
        X canon=x[i];
        for(int c=0;c<=int(p==q);c++){
            X z=x[i];if(c)for(int j=0;j<4;j++)z[j]=d[j]-z[j];
            for(int j=0;j<4;){int e=j+1;while(e<4&&d[e]==d[j])++e;sort(z.begin()+j,z.begin()+e);j=e;}
            canon=min(canon,z);
        }
        orb[id.at(code(canon))].push_back(i);
    }
    int total=wt(s);
    for(int i=0;i<N&&total>=T;i++)if(!orb[i].empty()){
        tick();
        B sub=both(s,A[i]);del(sub,i);path={i};
        if(dfs(sub,T-w[i]))return true;
        for(int v:orb[i]){del(s,v);total-=w[v];}
    }
    return false;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    while(cin>>p>>q>>T>>ms>>d[0]>>d[1]>>d[2]>>d[3]){
        graph();nodes=0;win.clear();deadline=C::now()+chrono::milliseconds(ms);
        int r=0;try{r=solve();}catch(Timeout&){r=2;}
        cout<<r<<" "<<N<<" "<<nodes;
        if(r==1)for(int i:win)for(int v:x[i])cout<<" "<<v;
        cout<<endl;
    }
}
'''
def parts(n):
    return [(a,b,c,n-a-b-c)
            for a in range(1,n//4+1) for b in range(a,(n-a)//3+1)
            for c in range(b,(n-a-b)//2+1)]

jobs=[(n,p,q,d) for n in range(14,27) for p,q in pairs for d in parts(n)]
print("Four-block census:",len(jobs),"instances;",[(n,len(parts(n))) for n in range(14,27)],flush=True)
with TemporaryDirectory() as tmp:
    source=Path(tmp)/"s.cpp";exe=Path(tmp)/"s"
    source.write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(source),"-o",str(exe)],check=True)
    with subprocess.Popen([str(exe)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as proc:
        def run(case,ms,target=None):
            n,p,q,d=case
            print(p,q,benchmark(n,p,q)+1 if target is None else target,ms,*d,file=proc.stdin,flush=True)
            st,N,nodes,*r=map(int,proc.stdout.readline().split())
            L=[tuple(r[i:i+4]) for i in range(0,len(r),4)]
            if st==1 and target is None:
                verify(n,p,q,d,L);proc.stdin.close();raise SystemExit
            return st,N,nodes,L

        # Positive and negative controls for exact threshold handling.
        for case in [(14,2,2,(2,2,4,6)),(16,2,2,(4,4,4,4)),(18,3,5,(2,2,7,7))]:
            n,p,q,d=case
            best=0
            for i in range(1,15):
                a=sum(t for j,t in enumerate(d) if i>>j&1);b=n-a
                if a>=p and b>=q and (a-p)%2==(b-q)%2==0:
                    best=max(best,sum(comb(a,z) for z in range((a-p)//2+1))*
                                  sum(comb(b,z) for z in range((b-q)//2+1)))
            assert best>0
            st,N,nodes,L=run(case,5000,best)
            assert st==1 and len(L)==len(set(L))
            assert sum(prod(comb(t,v) for t,v in zip(d,x)) for x in L)>=best
            for x,y in combinations_with_replacement(L,2):
                v=[i+j-t for i,j,t in zip(x,y,d)]
                assert sum(max(0,z) for z in v)>=p and sum(max(0,-z) for z in v)>=q
        hard=(24,2,2,(6,6,6,6))
        s,N,nodes,_=run(hard,11000)
        print("Previous outstanding priority case",hard,"status",("exhausted","WIN","timeout")[s],
              "profiles",N,"nodes",nodes,flush=True)
        done_hard=(s==0)
        counts=Counter();late=[];attempted=0
        for i,case in enumerate(jobs):
            if monotonic()-start>=250:break
            n,p,q,d=case
            s=0 if case==hard and done_hard else run(case,150)[0]
            counts[n,s]+=1;attempted+=1
            if s==2:late.append(i)
            if i+1==len(jobs) or jobs[i+1][0]!=n:
                print("complete n",n,"exhausted",counts[n,0],"timeouts",counts[n,2],flush=True)
        rr=0
        for i in late.copy():
            if monotonic()-start>=262:break
            rr+=1
            if run(jobs[i],750)[0]==0:
                late.remove(i)
                counts[jobs[i][0],2]-=1;counts[jobs[i][0],0]+=1
        print("Attempted consecutive case IDs [0,",attempted,"); exhausted",attempted-len(late),
              "unresolved",len(late),"unattempted",len(jobs)-attempted,"retries",rr)
        print("Final (n,exhausted,timeout)",[(n,counts[n,0],counts[n,2]) for n in range(14,27)])
        print("Timeout IDs:",late if len(late)<160 else
              "zlib/base64 uint16 little-endian: "+base64.b64encode(zlib.compress(
                  b"".join(i.to_bytes(2,"little") for i in late))).decode())
        print("First unresolved cases:",[jobs[i] for i in late[:10]],flush=True)
        proc.stdin.close()
```
