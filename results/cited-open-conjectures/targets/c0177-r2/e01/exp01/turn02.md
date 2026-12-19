```python
from pathlib import Path
import subprocess, sys, time
import networkx as nx

work = Path("/tmp/cubic-d3-e56pcyy0")
sys.path.insert(0, str(work))
from packing import survey

src = r'''
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_set>
using namespace std;
using M = uint32_t;
constexpr int MAXN=22;
int n,depthv[MAXN],order_[MAXN];
M adj[MAXN],ball2[MAXN],all;
unordered_set<string> seen;
uint64_t nodes=0,accepted=0,reps=0;
M bit(int i){return M(1)<<i;}
int first(M s){return __builtin_ctz(s);}
int pop(M s){return __builtin_popcount(s);}
M take(M &s){M b=s&-s; s-=b; return b;}
M expand(M s){
    M t=s;
    while(s) t |= adj[first(take(s))];
    return t;
}
string code(const int *p){
    string s(1,char(63+n));
    unsigned acc=0; int k=0;
    for(int j=1;j<n;j++)
        for(int i=0;i<j;i++){
            acc=2*acc+!!(adj[p?p[j]:j]&bit(p?p[i]:i));
            if(++k==6){s+=char(63+acc);k=0;acc=0;}
        }
    if(k) s+=char(63+(acc<<(6-k)));
    return s;
}
// All BFS codes for this graph: any root, all orders of new neighbours.
void mark(int i,int k,M discovered){
    if(k==n){seen.insert(code(order_));return;}
    assert(i<k);
    M a=adj[order_[i]]&~discovered;
    int x[3],m=0;
    for(M b=a;b;) x[m++]=first(take(b));
    do{
        for(int j=0;j<m;j++) order_[k+j]=x[j];
        mark(i+1,k+m,discovered|a);
    }while(next_permutation(x,x+m));
}
void accept(){
    accepted++;
    string s=code(nullptr);
    if(seen.count(s)) return;
    for(int u=0;u<n;u++) assert(expand(expand(expand(bit(u))))==all);
    reps++;
    cout<<s<<'\n';
    for(int r=0;r<n;r++){
        order_[0]=r;
        mark(0,1,bit(r));
    }
    assert(seen.count(s));
}
void visit(int i,int k,M fixed);
void row(int i,int k,M old,int fresh,M fixed){
    if(k+fresh>n || (fresh && depthv[i]>=3)) return;
    M added=old|((bit(k+fresh)-bit(k)));
    adj[i]|=added;
    for(M b=added;b;) adj[first(take(b))]|=bit(i);
    for(int j=k;j<k+fresh;j++) depthv[j]=depthv[i]+1;
    M closed=adj[i]|bit(i);
    bool ok=true;
    // Previously fixed radius-two balls must meet this now fixed radius-one ball.
    for(M b=fixed;b&&ok;) ok=bool(ball2[first(take(b))]&closed);
    M done=bit(i+1)-1;
    for(M b=closed&done&~fixed;b&&ok;){
        M ubit=take(b); int u=first(ubit);
        if(adj[u]&~done) continue;
        fixed|=ubit;
        M B=ball2[u]=expand(adj[u]|ubit);
        // Every previously finished vertex must be within three of u.
        M remaining=done&~B;
        while(remaining&&ok) ok=bool(adj[first(take(remaining))]&B);
        // At most one additional vertex can be reached per open stub in B.
        if(ok && i>=3 && n>=16){
            M C=expand(B);
            int need=pop(all&~C);
            for(M t=B&~done;t && need>0;)
                need-=3-pop(adj[first(take(t))]);
            ok=need<=0;
        }
    }
    if(ok) visit(i+1,k+fresh,fixed);
    for(M b=added;b;) adj[first(take(b))]^=bit(i);
    adj[i]^=added;
}
void visit(int i,int k,M fixed){
    nodes++;
    if(i==n){assert(fixed==all);accept();return;}
    if(i==k || (depthv[i]==3 && k<n)) return;
    int d=3-pop(adj[i]);
    if(d==0){row(i,k,0,0,fixed);return;}
    assert(d<=2);
    M cand=(bit(k)-bit(i+1))&~adj[i];
    M free=0;
    while(cand){
        M b=take(cand);
        if(pop(adj[first(b)])<3) free|=b;
    }
    row(i,k,0,d,fixed);
    for(M t=free;t;){
        M b=take(t);
        row(i,k,b,d-1,fixed);
        if(d==2) for(M s=t;s;) row(i,k,b|take(s),0,fixed);
    }
}
int main(int argc,char**argv){
    n=atoi(argv[1]);assert(n>=4 && n<=MAXN);
    all=bit(n)-1;
    adj[0]=14;
    for(int i=1;i<=3;i++){depthv[i]=1;adj[i]=1;}
    auto start=chrono::steady_clock::now();
    visit(1,4,0);
    cerr<<"n="<<n<<" states="<<nodes<<" diameter-qualified BFS codes="<<accepted
        <<" distinct graphs="<<reps<<" cached codes="<<seen.size()
        <<" sec="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<'\n';
    assert(accepted==seen.size());
}
'''
(work/"bfs.cpp").write_text(src)
exe = str(work/"bfs")
subprocess.run(["g++","-O3","-std=c++17",str(work/"bfs.cpp"),"-o",exe],check=True)
for n in range(4,19,2):
    target = work/f"d3-{n}.g6"
    with target.open("wb") as f:
        p = subprocess.run([exe,str(n)], stdout=f, stderr=subprocess.PIPE,timeout=140)
    print(p.stderr.decode().strip(),flush=True)
    p.check_returncode()
    survey(n,(nx.from_graph6_bytes(s) for s in target.read_bytes().splitlines()),work)
```
