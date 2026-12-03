```python
from itertools import combinations_with_replacement
from functools import cache
from math import comb, prod
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import shutil, subprocess

start = monotonic()
ids = [5481,8165,8167,8171,8177,9800,9802,9804,9806,9807,11566,11572,
       11605,11607,11611,11613,11614,11615,11616,11618,11619,11623,11624,11625]
jobs = [(n,p,q,(a,b,c,n-a-b-c)) for n in range(14,27)
        for p,q in combinations_with_replacement(range(2,7),2)
        for a in range(1,n//4+1) for b in range(a,(n-a)//3+1)
        for c in range(b,(n-a-b)//2+1)]
assert len(jobs)==13530

@cache
def splits(n,p,q):
    def f(d,t):
        e=d-(d-t)%2
        return (1<<(d-e))*sum(comb(e,j) for j in range((e+t)//2,e+1))
    return [(a,f(a,p)*f(n-a,q)) for a in range(p,n-q+1)]

def check(case,L):
    n,p,q,d=case
    assert L and len(set(L))==len(L)
    assert all(len(x)==4 and all(0<=i<=t for i,t in zip(x,d)) for x in L)
    w=sum(prod(comb(t,i) for t,i in zip(d,x)) for x in L)
    a=b=n
    for x,y in combinations_with_replacement(L,2):
        v=[i+j-t for i,j,t in zip(x,y,d)]
        a=min(a,sum(max(0,z) for z in v))
        b=min(b,sum(max(0,-z) for z in v))
    assert a>=p and b>=q
    return w,a,b

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using B=vector<uint64_t>;
using X=array<int,4>;
using C=chrono::steady_clock;
int p,q,T,ms,mode,N,G;
X d;
vector<X>x;
vector<int>w,path,win;
vector<B>A;
struct Cut{B l,r;};
vector<Cut>cuts;
C::time_point deadline;
long long nodes,geo,xprune;
struct Timeout{};
void tick(){if(C::now()>=deadline)throw Timeout();}
int pc(uint64_t u){return __builtin_popcountll(u);}
int low(uint64_t u){return __builtin_ctzll(u);}
void add(B&s,int i){s[i>>6]|=1ULL<<(i&63);}
void del(B&s,int i){s[i>>6]&=~(1ULL<<(i&63));}
B both(const B&s,const B&t){B r(G);for(int j=0;j<G;j++)r[j]=s[j]&t[j];return r;}
B minusB(const B&s,const B&t){B r(G);for(int j=0;j<G;j++)r[j]=s[j]&~t[j];return r;}
int first(const B&s){for(int j=0;j<G;j++)if(s[j])return 64*j+low(s[j]);return -1;}
int wt(B const&s){int r=0;for(int j=0;j<G;j++)for(auto u=s[j];u;u&=u-1)r+=w[64*j+low(u)];return r;}
int binom(int a,int b){int r=1;for(int j=1;j<=min(b,a-b);j++)r=int(1LL*r*(a-j+1)/j);return r;}
void graph(){
    vector<pair<int,X>> verts;vector<X>grid;
    for(int a=0;a<=d[0];a++)for(int b=0;b<=d[1];b++)
    for(int c=0;c<=d[2];c++)for(int e=0;e<=d[3];e++){
        X u{a,b,c,e};grid.push_back(u);int hi=0,lo=0,h=1;
        for(int j=0;j<4;j++){int t=2*u[j]-d[j];hi+=max(0,t);lo+=max(0,-t);h*=binom(d[j],u[j]);}
        if(hi>=p&&lo>=q)verts.emplace_back(-h,u);
    }
    sort(verts.begin(),verts.end());x.clear();w.clear();
    for(auto &v:verts){x.push_back(v.second);w.push_back(-v.first);}
    N=w.size();G=(N+63)/64;A.assign(N,B(G));cuts.clear();
    for(auto u:grid){
        int idx=lower_bound(verts.begin(),verts.end(),make_pair(
            -binom(d[0],u[0])*binom(d[1],u[1])*binom(d[2],u[2])*binom(d[3],u[3]),u))-verts.begin();
        if(idx==N||x[idx]!=u)idx=-1;
        if(!mode&&idx<0)continue;
        B down(G),up(G),bad1(G),bad0(G);
        for(int i=0;i<N;i++){
            int hi=0,lo=0;bool le=true,ge=true;
            for(int j=0;j<4;j++){
                int t=u[j]+x[i][j]-d[j];hi+=max(0,t);lo+=max(0,-t);
                le&=x[i][j]<=u[j];ge&=x[i][j]>=u[j];
            }
            if(idx>=0&&hi>=p&&lo>=q)add(A[idx],i);
            if(mode){
                if(le)add(down,i);if(ge)add(up,i);
                if(hi<p)add(bad1,i);if(lo<q)add(bad0,i);
            }
        }
        // Every down(u) vertex conflicts with every bad1(u) vertex.
        // The up(u),bad0(u) cut is the order-reversed analogue.
        if(mode){
            if(first(down)>=0&&first(bad1)>=0)cuts.push_back({move(down),move(bad1)});
            if(first(up)>=0&&first(bad0)>=0)cuts.push_back({move(up),move(bad0)});
        }
    }
}
int color(B const&s,int n,int budget,B&rest){
    rest=s;B avail(G);
    while(n){
        int v=first(rest);if(w[v]>budget)break;
        budget-=w[v];avail=rest;
        for(int j=v/64;j<G;j++)while(avail[j]){
            int i=64*j+low(avail[j]);del(rest,i);--n;
            for(int z=j;z<G;z++)avail[z]&=~A[i][z];
        }
    }
    return n;
}
int geometric(const B&s,int n){
    if(!mode||n<55)return -1;
    // Rank cuts on the heaviest 72 remaining vertices. Sampling affects
    // branch selection only; both children of any selected cut are searched.
    vector<pair<int,uint64_t>>sample;int h=0;
    for(int j=0;j<G&&h<72;j++)if(s[j]){
        auto v=s[j];int a=pc(v);
        if(h+a>72){auto t=v;for(int k=0;k<72-h;k++)t&=t-1;v^=t;a=72-h;}
        sample.push_back({j,v});h+=a;
    }
    int at=-1,score=0;
    for(int k=0;k<(int)cuts.size();k++){
        auto &c=cuts[k];int a=0,b=0;
        for(auto [j,t]:sample){a+=pc(t&c.l[j]);b+=pc(t&c.r[j]);}
        int z=min(a,b)*(a+b);
        if(min(a,b)>=5&&z>score){at=k;score=z;}
    }
    return at;
}
// P is still available; E contains previously branched vertices compatible
// with the entire path. Seek a globally maximal winning clique. Such a clique
// exists whenever a winning clique exists, since weights are positive.
bool dfs(B s,B e,int need,int depth){
    if((++nodes&127)==1)tick();
    int base=path.size(),sum=0,n=0,few=N+1,piv=-1;
    for(int j=0;j<G;j++)for(auto u=s[j];u;u&=u-1){
        int i=64*j+low(u),deg=0;
        for(int z=0;z<G&&deg<few;z++)deg+=pc(s[z]&~A[i][z]);
        if(!deg){
            path.push_back(i);need-=w[i];del(s,i);
            for(int z=0;z<G;z++)e[z]&=A[i][z];
        }else{sum+=w[i];++n;if(deg<few){few=deg;piv=i;}}
    }
    if(need<=0){win=path;return true;}
    if(sum<need){path.resize(base);return false;}
    B opt;int m=color(s,n,need-1,opt);
    if(!m){path.resize(base);return false;}
    if(few+1<m){
        m=few+1;
        for(int j=0;j<G;j++)opt[j]=s[j]&~A[piv][j];add(opt,piv);
    }
    // A globally maximal extension omitting an excluded vertex must
    // select at least one of its conflicts. Zero such conflicts closes a node.
    int ep=-1;
    for(int j=0;j<G;j++)for(auto u=e[j];u;u&=u-1){
        int i=64*j+low(u),deg=0;
        for(int z=0;z<G&&deg<m;z++)deg+=pc(s[z]&~A[i][z]);
        if(deg<m){
            if(!deg){++xprune;path.resize(base);return false;}
            ep=i;m=deg;
        }
    }
    if(ep>=0)for(int j=0;j<G;j++)opt[j]=s[j]&~A[ep][j];
    int cut=(m>=5&&depth<13)?geometric(s,n):-1;
    if(cut>=0){
        ++geo;
        if(dfs(minusB(s,cuts[cut].l),e,need,depth+1)||
           dfs(minusB(s,cuts[cut].r),e,need,depth+1))return true;
    }else{
        for(int j=0;j<G;j++)for(auto u=opt[j];u;u&=u-1){
            int i=64*j+low(u);del(s,i);path.push_back(i);
            if(dfs(both(s,A[i]),both(e,A[i]),need-w[i],depth+1))return true;
            path.pop_back();add(e,i);
        }
    }
    path.resize(base);return false;
}
bool solve(){
    B s(G,~0ULL),e(G);
    if(N%64)s.back()=(1ULL<<(N%64))-1;
    vector<vector<int>>orb(N);
    for(int i=0;i<N;i++){
        X canon=x[i];
        for(int f=0;f<=int(p==q);f++){
            X z=x[i];if(f)for(int j=0;j<4;j++)z[j]=d[j]-z[j];
            for(int j=0;j<4;){int k=j+1;while(k<4&&d[k]==d[j])++k;sort(z.begin()+j,z.begin()+k);j=k;}
            canon=min(canon,z);
        }
        int a=0,b=N;while(a<b){
            int m=(a+b)/2;
            if(w[m]>w[i]||(w[m]==w[i]&&x[m]<canon))a=m+1;else b=m;
        }
        if(a>=N||x[a]!=canon)abort();
        orb[a].push_back(i);
    }
    int total=wt(s);
    for(int i=0;i<N&&total>=T;i++)if(!orb[i].empty()){
        tick();B sub=both(s,A[i]);del(sub,i);path={i};
        if(dfs(sub,both(e,A[i]),T-w[i],0))return true;
        for(int v:orb[i]){del(s,v);add(e,v);total-=w[v];}
    }
    return false;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    while(cin>>p>>q>>T>>ms>>mode>>d[0]>>d[1]>>d[2]>>d[3]){
        graph();nodes=geo=xprune=0;win.clear();deadline=C::now()+chrono::milliseconds(ms);
        int st=0;try{st=solve();}catch(Timeout&){st=2;}
        cout<<st<<" "<<N<<" "<<nodes<<" "<<geo<<" "<<xprune;
        if(st==1)for(int i:win)for(int z:x[i])cout<<" "<<z;
        cout<<endl;
    }
}
'''

with TemporaryDirectory() as tmp:
    source=Path(tmp)/"s.cpp";exe=Path(tmp)/"s"
    source.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-march=native",
                    str(source),"-o",str(exe)],check=True)
    with subprocess.Popen([str(exe)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as proc:
        def run(case,ms,mode,target=None):
            n,p,q,d=case
            M=max(v for _,v in splits(n,p,q))
            print(p,q,M+1 if target is None else target,ms,mode,*d,file=proc.stdin,flush=True)
            st,N,nodes,geo,xcut,*r=map(int,proc.stdout.readline().split())
            if st==1:
                L=[tuple(r[i:i+4]) for i in range(0,len(r),4)]
                w,a,b=check(case,L)
                assert w>=(M+1 if target is None else target)
                if w>M:
                    independent=max((1<<(n-i-j))*
                                    sum(comb(i,t) for t in range((i-p)//2+1))*
                                    sum(comb(j,t) for t in range((j-q)//2+1))
                                    for i in range(p,n-q+1,2) for j in range(q,n-i+1,2))
                    assert M==independent
                    print("WIN",case,sorted(L),"size, minima",w,a,b,"all splits",splits(n,p,q),flush=True)
                    proc.stdin.close();raise SystemExit
            return st,N,nodes,geo,xcut

        # Exact positive/negative controls, including mixed union/intersection parameters.
        for mode in (0,1):
            for case in [(14,2,2,(2,2,4,6)),(16,2,2,(4,4,4,4)),(18,3,5,(2,2,7,7))]:
                n,p,q,d=case
                T=max(sum(comb(a,j) for j in range((a-p)//2+1))*
                      sum(comb(n-a,j) for j in range((n-a-q)//2+1))
                      for mask in range(1,15) for a in [sum(v for j,v in enumerate(d) if mask>>j&1)]
                      if p<=a<=n-q and (a-p)%2==(n-a-q)%2==0)
                assert run(case,5000,mode,T)[0]==1
                assert run(case,5000,mode)[0]==0

        late=set(ids)
        for mode,budget in [(1,3500),(0,6000),(1,18000),(0,24000)]:
            for i in sorted(late):
                ms=min(budget,int((267-(monotonic()-start))*1000))
                if ms<250:break
                r=run(jobs[i],ms,mode)
                print(i,jobs[i],"geometry",mode,("exhausted","WIN","timeout")[r[0]],
                      "profiles/nodes/geometric branches/exclusion prunes",r[1:],flush=True)
                if r[0]==0:late.remove(i)
            if not late or monotonic()-start>=266:break
        print("Four-block census now:",13530-len(late),"exhausted;",len(late),"timeouts; 0 unattempted")
        print("Unresolved IDs and cases:",[(i,jobs[i]) for i in sorted(late)],flush=True)
        proc.stdin.close()
```
