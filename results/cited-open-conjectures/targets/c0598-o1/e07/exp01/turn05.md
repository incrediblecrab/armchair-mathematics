```python
from itertools import combinations as C, combinations_with_replacement as R
from functools import lru_cache
from collections import Counter
import subprocess, tempfile, shutil
from pathlib import Path

def types(m):
    F=(1<<m)-1
    I=[x for x in range(F+1) if not x&(((x<<1)&F)|(x>>(m-1)))]
    sides=[s for s in R(I,3) if s[0]|s[1]|s[2]==F and not s[0]&s[1]&s[2]]
    @lru_cache(None)
    def parts(x):
        if not x: return [()]
        return [(z,)+t for z in I if z&(x&-x) and z&x==z for t in parts(x^z)]
    P=[1<<i|1<<j for i,j in C(range(m),2) if 1<j-i<m-1]
    maps=[[sum(1<<((d*i+s)%m) for i in range(m) if x>>i&1) for x in range(F+1)]
          for d in (-1,1) for s in range(m)]
    seen=set()
    for a,b in R(sides,2):
        ab=a+b
        ds=[sum(x>>i&1 for x in ab) for i in range(m)]
        if max(ds)>3: continue
        for w in parts(sum(1<<i for i,d in enumerate(ds) if d==2)):
            key=a,b,tuple(sorted(w))
            if key in seen: continue
            c=ab+w
            if not all(any(x&p==p for x in c) for p in P): continue
            def ring(cols):
                return tuple(sum(1<<j for j,x in enumerate(cols) if x>>i&1)
                             for i in range(m))
            if len(set(ring(c)))!=m: continue
            orb=[]
            for f in maps:
                u,v=sorted(tuple(sorted(f[x] for x in side)) for side in (a,b))
                orb.append((u,v,tuple(sorted(f[x] for x in w))))
            seen.update(orb)
            u,v,z=min(orb)
            yield (7,56)+ring(u+v+z)

T=[s for m in (4,5,6) for s in sorted(types(m))]
assert len(T)==102
# The two deletions were C6 types: IDs 32 and one of the >10-label
# types, or IDs 32 and a second <=10-label type. Use the printed live list.
ids=[*range(32),*range(33,79),*range(82,97),99,100,101]
assert all(max(T[h])<1024 for h in ids)

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <vector>
using namespace std;
using B=__uint128_t;
using U=unsigned long long;
B one(int i){return B(1)<<i;}
int idx(B x){return U(x)?__builtin_ctzll(U(x)):64+__builtin_ctzll(U(x>>64));}
int pc(B x){return __builtin_popcountll(U(x))+__builtin_popcountll(U(x>>64));}
B N[120], nb[120],F; int tr[120],id[1024],g[120][120];
vector<int> pats[1024],s; vector<vector<B>> found;
int h;
long long nodes,leaves; bool timed;
chrono::steady_clock::time_point deadline;

void init(){
    int n=0;
    for(int x=0;x<1024;x++)if(__builtin_popcount(x)==3){tr[n]=x;id[x]=n++;} 
    assert(n==120); F=one(120)-1;
    for(int i=0;i<n;i++){
        for(int j=0;j<n;j++)if(!(tr[i]&tr[j]))g[i][j]=1,nb[i]|=one(j);
        N[i]=nb[i]|one(i);
    }
    for(int e=0;e<1024;e++)for(int p=0;p<32;p++){
        int A[6]={},z=0;
        for(int j=0;j<5;j++)for(int i=0;i<j;i++,z++)if(e>>z&1)A[i]|=1<<j,A[j]|=1<<i;
        for(int j=0;j<5;j++)if(p>>j&1)A[j]|=32,A[5]|=1<<j;
        int n1=0,n2=0;
        for(int v:A)n1+=__builtin_popcount(v)==1,n2+=__builtin_popcount(v)==2;
        if(n1!=2||n2!=4)continue;
        int reach=1;
        for(int z=0;z<5;z++)for(int i=0;i<6;i++)if(reach>>i&1)reach|=A[i];
        if(reach==63)pats[e].push_back(p);
    }
}
// Filter one-vertex extensions newly impossible after v joins the selected set.
B add(B A,int v){
    int n=s.size(); 
    for(int l=3;l<n;l++)for(int k=2;k<l;k++)for(int j=1;j<k;j++){
        int b=s[j],c=s[k],d=s[l];
        int fixed=(g[b][c]<<2)|(g[b][d]<<4)|(g[c][d]<<5)|
                  (g[b][v]<<7)|(g[c][v]<<8)|(g[d][v]<<9);
        for(int i=0;i<j;i++){
            int a=s[i];
            int e=fixed|g[a][b]|(g[a][c]<<1)|(g[a][d]<<3)|(g[a][v]<<6);
            for(int p:pats[e]){
                B X=(p&1?nb[a]:~nb[a])&(p&2?nb[b]:~nb[b])&(p&4?nb[c]:~nb[c])
                   &(p&8?nb[d]:~nb[d])&(p&16?nb[v]:~nb[v]);
                A&=~(X&~(one(a)|one(b)|one(c)|one(d)|one(v)));
            }
        }
    }
    return A;
}
B hood(B x){B y=x;for(;x;x&=x-1)y|=nb[idx(x)];return y;}
bool chordal(B x){
    while(x){
        B z=x;
        for(;z;z&=z-1){
            int i=idx(z);B t=x&nb[i],u=t;
            while(u && !(t&~N[idx(u)]))u&=u-1;
            if(!u){x^=one(i);break;}
        }
        if(!z)return false;
    }
    return true;
}
void dfs(B S,B A){
    ++nodes;
    if((nodes&255)==0 && chrono::steady_clock::now()>=deadline){timed=true;return;}
    assert((S&A)==S);
    B best=0;int sz=121;
    auto clause=[&](B w){int n=pc(w);if(n<sz)sz=n,best=w;};
    int n=s.size();
    for(int i=0;i<n;i++)for(int j=0;j<i;j++){
        B R=A&~(N[s[i]]|N[s[j]]);
        if(pc(R)<4)return;
        for(int k=0;k<j;k++){
            B w=R&~N[s[k]];
            if(!w)return;
            if(!(w&S))clause(w);
        }
    }
    for(int i:s){
        B V[5]={one(i)},P[5]={one(i)};
        for(int d=1;d<=4;d++)V[d]=hood(V[d-1])&A,P[d]=hood(P[d-1])&S;
        if(S&~V[4])return;
        // A selected j not within four selected steps of i needs a
        // first unselected vertex on a path of at most four steps.
        B need=S&~P[4];
        if(need){
            B X[4];for(int d=0;d<4;d++)X[d]=hood(P[d])&(A^S);
            for(;need;need&=need-1){
                int j=idx(need);if(j>i)continue;
                B back=one(j),w=0;
                for(int d=3;d>=0;d--){w|=back&X[d];if(d)back=hood(back)&A;}
                if(!w)return;
                clause(w);
            }
        }
    }
    for(int i=0;i<n;i++)for(int j=0;j<i;j++){
        B R=A&~(N[s[i]]|N[s[j]]);
        if(chordal(R))return;
        if(sz>1 && chordal(R&S)){
            // Greedily grow a chordal subset. Its complement hits every hole.
            B sub=R&S,w=0;
            for(B z=R&~S;z;z&=z-1){
                B v=z&-z;
                if(chordal(sub|v))sub|=v;else w|=v;
            }
            if(!w)return;
            clause(w);
        }
    }
    if(!sz)return;
    if(A==S){
        leaves++;
        if(leaves<=3){
            cout<<"CANDIDATE "<<h<<":";
            for(int x:s)cout<<" "<<tr[x];
            cout<<endl;
        }
        return;
    }
    if(sz==121){best=(A^S)&-(A^S);sz=1;
        dfs(S,A^best);if(timed)return;
    }
    for(;best;best&=best-1){
        int v=idx(best);B b=one(v);
        B next=add(A,v);assert(!(S&~next));
        s.push_back(v);dfs(S|b,next);s.pop_back();if(timed)return;
        A^=b;
    }
}
int main(){
    init();int rows;cin>>rows;
    long long all=0,totalleaves=0;vector<int> incomplete,done;
    while(rows--){
        int m;cin>>h>>m;
        B S=0,A=F;s.clear();nodes=leaves=0;timed=false;
        for(int i=0;i<m;i++){int x;cin>>x;int v=id[x];assert(A&one(v));
            A=add(A,v);s.push_back(v);S|=one(v);}
        deadline=chrono::steady_clock::now()+chrono::milliseconds(2050);
        dfs(S,A);all+=nodes;totalleaves+=leaves;
        (timed?incomplete:done).push_back(h);
        if(h<5 || !(h%10))cout<<"seed "<<h<<" nodes "<<nodes<<" complete "<<!timed<<" leaves "<<leaves<<endl;
    }
    cout<<"completed "<<done.size()<<"; unfinished IDs:";
    for(int t:incomplete)cout<<" "<<t;
    cout<<"\nnodes "<<all<<"; candidate leaves "<<totalleaves<<endl;
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/'search.cpp'; p.write_text(cpp); exe=p.with_suffix('')
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",str(p),"-o",str(exe)],check=True)
    data=str(len(ids))+"\n"+"\n".join(" ".join(map(str,(h,len(T[h]),*T[h]))) for h in ids)
    subprocess.run([str(exe)],input=data,text=True,check=True)
```
