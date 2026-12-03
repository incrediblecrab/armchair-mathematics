```python
from itertools import combinations_with_replacement, product
from math import comb, prod
from collections import Counter
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import shutil, subprocess

start = monotonic()

@cache
def tail(d, t):
    return sum(comb(d, j) for j in range((d+t)//2, d+1))

@cache
def benchmark(n, p, q):
    return max((1 << (n-a-b)) * tail(a,p) * tail(b,q)
               for a in range(p,n-q+1,2) for b in range(q,n-a+1,2))

def verify(n,p,q,d,L):
    assert len(set(L)) == len(L)
    size = sum(prod(comb(t,i) for t,i in zip(d,x)) for x in L)
    low1 = low0 = n
    for x,y in combinations_with_replacement(L,2):
        low1 = min(low1, sum(max(0,i+j-t) for i,j,t in zip(x,y,d)))
        low0 = min(low0, sum(max(0,t-i-j) for i,j,t in zip(x,y,d)))
    def single(a,t):
        active = a-((a-t)%2)
        return (1<<(a-active))*sum(comb(active,i) for i in range((active-t)//2+1))
    by_split = [(a,single(a,p)*single(n-a,q)) for a in range(p,n-q+1)]
    assert low1 >= p and low0 >= q and size > max(v for _,v in by_split) == benchmark(n,p,q)
    print("WIN", (n,p,q), d, sorted(L), "size/min common ones/min common zeros",
          (size,low1,low0), "physical split sizes", by_split, flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using B=vector<uint64_t>;
using X=array<int,4>;
using Clock=chrono::steady_clock;
int k,p,q,target,N,G,stepms; X d;
long long nodes;
vector<X> x; vector<int>w; vector<B>A;
vector<int> chosen,win;
Clock::time_point endat;
int ix(uint64_t u){return __builtin_ctzll(u);}
int pop(uint64_t u){return __builtin_popcountll(u);}
void clearbit(B &s,int i){s[i/64]&=~(1ULL<<(i%64));}
void setbit(B &s,int i){s[i/64]|=1ULL<<(i%64);}
bool has(const B&s,int i){return (s[i/64]>>(i%64))&1;}
int first(const B&s){
    for(int j=0;j<G;j++)if(s[j])return 64*j+ix(s[j]);
    return -1;
}
B meet(const B&s,const B&t){
    B b(G);
    for(int j=0;j<G;j++)b[j]=s[j]&t[j];
    return b;
}
struct Timeout{};
void tick(){if(Clock::now()>=endat)throw Timeout();}
bool dfs(B s,int need){
    if((++nodes & 127)==1)tick();
    int base=chosen.size(), total=0, pivot=-1, few=N+1, candidates=0;
    for(int j=0;j<G;j++)for(uint64_t u=s[j];u;u&=u-1){
        int i=j*64+ix(u), degree=0;
        for(int z=0;z<G && degree<few;z++)degree+=pop(s[z]&~A[i][z]);
        if(!degree){chosen.push_back(i);need-=w[i];clearbit(s,i);}
        else{
            if(degree<few){few=degree;pivot=i;}
            total+=w[i];candidates++;
        }
    }
    if(need<=0){win=chosen;return true;}
    if(total<need){chosen.resize(base);return false;}
    B rest=s;
    int budget=need-1,nrest=candidates;
    while(true){
        int hi=first(rest);
        if(hi<0){chosen.resize(base);return false;}
        if(w[hi]>budget)break;
        budget-=w[hi];
        B avail=rest;
        for(int j=hi/64;j<G;j++)while(avail[j]){
            int i=64*j+ix(avail[j]);clearbit(rest,i);--nrest;
            for(int z=j;z<G;z++)avail[z]&=~A[i][z];
        }
    }
    B opt=rest;
    if(few+1<nrest){
        for(int j=0;j<G;j++)opt[j]=s[j]&~A[pivot][j];
        setbit(opt,pivot);
    }
    for(int j=0;j<G;j++)for(uint64_t u=opt[j];u;u&=u-1){
        int i=j*64+ix(u);
        clearbit(s,i);chosen.push_back(i);
        if(dfs(meet(s,A[i]),need-w[i]))return true;
        chosen.pop_back();
    }
    chosen.resize(base);return false;
}
int binom(int a,int b){
    int h=1;
    for(int j=1;j<=min(b,a-b);j++)h=(int)((long long)h*(a-j+1)/j);
    return h;
}
void makegraph(){
    vector<pair<int,X>> verts;
    X z{};
    while(true){
        int hi=0,lo=0,wt=1;
        for(int j=0;j<k;j++){
            hi+=max(0,2*z[j]-d[j]);lo+=max(0,d[j]-2*z[j]);wt*=binom(d[j],z[j]);
        }
        if(hi>=p&&lo>=q)verts.emplace_back(-wt,z);
        int j=0;while(j<k&&z[j]==d[j])z[j++]=0;
        if(j==k)break;
        ++z[j];
    }
    sort(verts.begin(),verts.end()); x.clear();w.clear();
    for(auto &v:verts){w.push_back(-v.first);x.push_back(v.second);}
    N=w.size();G=(N+63)/64;A.assign(N,B(G));
    for(int i=0;i<N;i++)for(int l=0;l<=i;l++){
        int hi=0,lo=0;
        for(int j=0;j<k;j++){int t=x[i][j]+x[l][j]-d[j];hi+=max(0,t);lo+=max(0,-t);}
        if(hi>=p&&lo>=q){setbit(A[i],l);setbit(A[l],i);}
    }
}
// Test all possible first occupied orbits, not just invariant cliques.
// Sending one member of that orbit to its representative preserves every orbit.
bool solve(){
    B s(G,~0ULL);if(N%64)s.back()=(1ULL<<(N%64))-1;
    vector<vector<int>> orbit(N);
    for(int i=0;i<N;i++){
        X canon=x[i];
        for(int c=0;c<=int(p==q);c++){
            X z=x[i];if(c)for(int j=0;j<k;j++)z[j]=d[j]-z[j];
            for(int j=0;j<k;){
                int e=j+1;while(e<k&&d[e]==d[j])e++;
                sort(z.begin()+j,z.begin()+e);j=e;
            }
            canon=min(canon,z);
        }
        int a=0,b=N;
        while(a<b){
            int m=(a+b)/2;
            if(w[m]>w[i]||(w[m]==w[i]&&x[m]<canon))a=m+1;else b=m;
        }
        if(a>=N||x[a]!=canon)abort();
        orbit[a].push_back(i);
    }
    int total=accumulate(w.begin(),w.end(),0);
    for(int i=0;i<N&&total>=target;i++)if(!orbit[i].empty()){
        tick();
        B sub=meet(s,A[i]);clearbit(sub,i);
        chosen={i};
        if(dfs(sub,target-w[i]))return true;
        for(int v:orbit[i]){clearbit(s,v);total-=w[v];}
    }
    return false;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    while(cin>>p>>q>>target>>stepms>>k){
        d={};for(int j=0;j<k;j++)cin>>d[j]; makegraph();win.clear();nodes=0;
        endat=Clock::now()+chrono::milliseconds(stepms);
        int r=0;try{r=solve()?1:0;}catch(Timeout&){r=2;}
        cout<<r<<" "<<N<<" "<<nodes;
        if(r==1)for(int i:win)for(int j=0;j<k;j++)cout<<" "<<x[i][j];
        cout<<endl;
    }
}
'''

hard = [(20,2,2,(5,5,5,5)),(26,2,2,(2,12,12)),(26,2,2,(2,2,10,12)),
        (26,2,4,(4,4,4,14)),(26,3,3,(2,2,11,11)),(16,2,2,(4,4,4,4)),
        (22,2,2,(2,2,8,10)),(24,2,2,(6,6,6,6)),(24,4,4,(6,6,6,6)),
        (18,2,2,(2,2,6,8)),(21,2,3,(4,4,4,9)),(25,2,3,(5,5,5,10)),
        (25,2,4,(1,6,6,12)),(23,2,2,(1,2,10,10)),(23,2,3,(1,7,7,8))]

def triples(n):
    return [(a,b,n-a-b) for a in range(1,n//3+1) for b in range(a,(n-a)//2+1)]

with TemporaryDirectory() as tmp:
    cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
    if not cc:
        print("No C++ compiler: no new cases attempted.")
    else:
        source=Path(tmp)/"search.cpp"
        exe=Path(tmp)/"search"
        source.write_text(src)
        subprocess.run([cc,"-std=c++17","-O3","-march=native",str(source),"-o",str(exe)],check=True)
        with subprocess.Popen([str(exe)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as proc:
            def test(n,p,q,d,ms):
                print(p,q,benchmark(n,p,q)+1,ms,len(d),*d,file=proc.stdin,flush=True)
                st,N,nodes,*r=map(int,proc.stdout.readline().split())
                if st==1:
                    verify(n,p,q,d,[tuple(r[i:i+len(d)]) for i in range(0,len(r),len(d))])
                    proc.stdin.close()
                    raise SystemExit
                return ("timeout" if st==2 else "exhausted",N,nodes)
            left=[]
            for n,p,q,d in hard:
                res=test(n,p,q,d,3500)
                print("retry",(n,p,q),d,res,flush=True)
                if res[0]=="timeout":left.append((n,p,q,d))
            print("original timeouts left",left,flush=True)
            solved=set()
            late=set()
            counts=Counter()
            params=[(2,2),(2,3),(3,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),
                    (4,4),(4,5),(4,6),(5,5),(5,6),(6,6)]
            for p,q in params:
                for n in range(14,27):
                    for d in triples(n):
                        if monotonic()-start>=235:break
                        status,N,nodes=test(n,p,q,d,160)
                        counts[p,q,status]+=1
                        (solved if status=="exhausted" else late).add((n,p,q,d))
                    if monotonic()-start>=235:break
                print("all three-block layouts",(p,q),"exhausted",counts[p,q,"exhausted"],
                      "timeout",counts[p,q,"timeout"],flush=True)
                if monotonic()-start>=235:break
            for case in sorted(late):
                if monotonic()-start>=258:break
                if test(*case,1400)[0]=="exhausted":
                    late.remove(case);solved.add(case)
            print("Three-block coverage",len(solved),"exhausted",len(late),"timeouts",
                  15*sum(len(triples(n)) for n in range(14,27))-len(solved)-len(late),"unattempted")
            print("Timeout sample",sorted(late)[:15])
            print("Fully exhausted (n,p,q) counts by (p,q):",
                  {pair:sum(all((n,*pair,d) in solved for d in triples(n)) for n in range(14,27))
                   for pair in params})
            proc.stdin.close()
```
