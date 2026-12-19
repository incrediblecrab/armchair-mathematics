```python
from itertools import combinations
from collections import Counter
import numpy as np
import subprocess, tempfile
from pathlib import Path

E = set(combinations(range(4), 2)) | {(i,j) for i in range(4) for j in range(4,15)}
E |= {(4,11),(4,5),(5,8),(7,8),(12,13),(13,14),(4,10),(5,6),(8,9)}
E = sorted(E)
N = [sum(1 << (x^y^v) for x,y in E if v in (x,y)) for v in range(15)]
U = np.arange(32768, dtype=np.uint16)
wt = np.array([i.bit_count() for i in range(32768)], dtype=np.uint8)
om = np.zeros(32768, dtype=np.uint8)
for m in range(1,32768):
    b = m & -m
    om[m] = max(om[m^b], 1+int(om[m & N[b.bit_length()-1]]))
need = np.zeros_like(U)
for v in range(15):
    need |= (((U & (1<<v)) == 0) & (om[U & N[v]] < 4)).astype(np.uint16) << v
def perm(swaps):
    p = list(range(15))
    for x,y in swaps:
        p[x],p[y] = p[y],p[x]
    return tuple(p)
gens = [perm([x]) for x in [(0,1),(1,2),(2,3),(10,11),(7,9),(12,14)]]
gens += [perm([(4,8),(10,7),(11,9)])]
I = tuple(range(15))
group, stack = {I}, [I]
while stack:
    p = stack.pop()
    for q in gens:
        r = tuple(p[q[i]] for i in range(15))
        if r not in group:
            group.add(r)
            stack.append(r)
P = np.zeros((len(group),32768), dtype=np.uint16)
for i,p in enumerate(sorted(group)):
    for j in range(15):
        P[i] |= ((U >> j) & 1) << p[j]
rep = P.min(axis=0)
rows = []
for z in [1,0]:
    for aa in U[(rep == U) & (wt+z >= 5) & (2*wt+z <= 14)]:
        a = int(aa)
        na = int(need[a])
        if na and not z:
            continue
        ok = (wt >= wt[a]) & (wt+int(wt[a])+z <= 14)
        ok &= (wt != wt[a]) | (rep >= a)
        if z:
            B = U[ok & ((U & na) == na) & ((need & a) == need)]
            for v in range(15):
                bad = ((need[B] | na) & (1<<v)) != 0
                B = B[~bad | (om[B & a & N[v]] >= 3)]
        else:
            B = U[ok & (need == 0) & (om[U & a] >= 4)]
        if len(B):
            stab = np.flatnonzero(P[:,a] == a)
            for bb in B[P[np.ix_(stab,B)].min(axis=0) == B]:
                b = int(bb)
                if rep[b] == a and P[P[:,b] == a,a].min() < b:
                    continue
                rows.append((a,b,z))
assert len(rows) == 12753
rows.sort(key=lambda r: not (r[2] and r[0].bit_count()==5 and r[1].bit_count()==8))

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using M=uint64_t;
using U=uint32_t;
using A=array<int,17>;
using W=pair<M,U>;
int pc(int m){return __builtin_popcount(m);}
int ix(int m){return __builtin_ctz(m);}
const int FULL=(1<<17)-1;
int X[59],Y[59];
M oldbit[17][17];
U newbit[17][17];
A base{};
void add(A& g,int x,int y){g[x]|=1<<y;g[y]|=1<<x;}
void cut(A& g,int x,int y){g[x]&=~(1<<y);g[y]&=~(1<<x);}

// Each record gives the exact old and new edges of one non-induced witness.
struct Find {
    A g;
    int c[4],p[6],required,priority;
    bool first,heavy=false;
    vector<W> w;
    Find(A a,int x=-1,int y=-1,bool stop=false,int pref=0):
        g(a),required(x<0?0:((1<<x)|(1<<y))),priority(pref),first(stop){
        if(x>=0)add(g,x,y);
        int eligible=0;
        for(int i=0;i<17;i++)if(pc(g[i])>=9)eligible|=1<<i;
        centers(0,0,eligible,FULL);
        if(!first){sort(w.begin(),w.end());w.erase(unique(w.begin(),w.end()),w.end());}
    }
    bool path(int t,int avail,int chosen,int cm){
        if(t==6){
            if(p[0]>p[5] || (required & ~(chosen|cm)))return false;
            if(required && !(required&cm)){
                bool uses=false;
                for(int i=1;i<6;i++)uses |= (((1<<p[i])|(1<<p[i-1]))==required);
                if(!uses)return false;
            }
            heavy |= (cm&priority)!=0;
            M o=0;U n=0;
            auto edge=[&](int i,int j){o|=oldbit[i][j];n|=newbit[i][j];};
            for(int i=0;i<4;i++){
                for(int j=0;j<i;j++)edge(c[i],c[j]);
                for(int j=0;j<6;j++)edge(c[i],p[j]);
            }
            for(int i=1;i<6;i++)edge(p[i-1],p[i]);
            w.emplace_back(o,n);
            return first;
        }
        int q=t?(avail&g[p[t-1]]):avail;
        while(q){int b=q&-q;q-=b;p[t]=ix(b);
            if(path(t+1,avail^b,chosen|b,cm))return true;
        }
        return false;
    }
    bool centers(int t,int cm,int opts,int pool){
        if(pc(pool)<10-t || (required&~(cm|pool)))return false;
        if(t==4)return path(0,pool,0,cm);
        while(pc(opts)>=4-t){
            int b=(priority&opts)?priority:(opts&-opts);
            opts^=b;c[t]=ix(b);
            if(centers(t+1,cm|b,opts&g[c[t]],pool&g[c[t]]))return true;
        }
        return false;
    }
};
struct D {M m;int touched;};
vector<D> ds[5];
void record(int d,M m){
    int t=0;
    for(M h=m;h;h&=h-1){
        int i=__builtin_ctzll(h);
        t|=(1<<X[i])|(1<<Y[i]);
    }
    ds[d].push_back({m,t&15});
}
void antichain(vector<U>& v,U m){
    for(U q:v)if((q&m)==q)return;
    v.erase(remove_if(v.begin(),v.end(),[m](U q){return (m&q)==m;}),v.end());
    v.push_back(m);
}
long long statc[5][6]{}, slim[5][6]{}, rowstat[2][4]{};
int defx[]={12,4,5},defy[]={14,8,13};
int main(){
    for(int i=0;i<59;i++){
        cin>>X[i]>>Y[i];int x=X[i],y=Y[i];add(base,x,y);
        oldbit[x][y]=oldbit[y][x]=M(1)<<i;
    }
    for(int i=0;i<15;i++)for(int j=15;j<17;j++)
        newbit[i][j]=newbit[j][i]=U(1)<<(i+15*(j-15));
    newbit[15][16]=newbit[16][15]=U(1)<<30;
    assert(Find(base,-1,-1,true).w.empty());
    cout<<"Unrepaired old seed pairs:";
    for(int x=0;x<15;x++)for(int y=x+1;y<15;y++)
        if(!(base[x]>>y&1) && Find(base,x,y,true).w.empty())cout<<" "<<x<<","<<y;
    cout<<endl;
    for(int i=0;i<59;i++)for(int j=0;j<i;j++){
        M m=(M(1)<<i)|(M(1)<<j);record(2,m);
        for(int k=0;k<j;k++)record(3,m|(M(1)<<k));
    }
    for(int i=4;i<15;i++)for(int j=4;j<15;j++)
        for(int k=4;k<15;k++)for(int l=4;l<15;l++)
            record(4,oldbit[0][i]|oldbit[1][j]|oldbit[2][k]|oldbit[3][l]);
    int a,b,z;
    while(cin>>a>>b>>z){
        int cost=pc(a)+pc(b)+z;
        bool s85=z&&pc(a)==5&&pc(b)==8;
        rowstat[s85][0]++;
        A g=base;
        for(int i=0;i<15;i++){
            if(a>>i&1)add(g,i,15);
            if(b>>i&1)add(g,i,16);
        }
        if(z)add(g,15,16);
        Find r0(g,12,14,false,s85?(1<<16):0);
        if(r0.heavy)rowstat[s85][3]++;
        if(r0.w.empty())continue;
        Find r1(g,4,8),r2(g,5,13);
        if(r1.w.empty() || r2.w.empty())continue;
        rowstat[s85][1]++;
        Find orig(g);
        if(orig.w.empty())continue; // No deleted edge could be repaired.
        rowstat[s85][2]++;
        vector<W>* defects[]={&r0.w,&r1.w,&r2.w};
        M removable=0;
        for(auto w:orig.w)removable|=w.first;
        for(int d=2;d<=4;d++)if(cost<=10+d){
            auto tick=[&](int j){statc[d][j]++;if(s85)slim[d][j]++;};
            for(D del:ds[d]){
                M m=del.m;
                if((a&b&15&~del.touched) || (m&~removable))continue;
                tick(0);
                M priv=0;bool free=true;
                for(auto w:orig.w){
                    M u=w.first&m;
                    if(!u){free=false;break;}
                    if(!(u&(u-1)))priv|=u;
                }
                if(!free || priv!=m)continue;
                tick(1);
                bool ok=true;
                vector<vector<U>> supports(3+d);
                for(int j=0;j<3;j++){
                    for(auto w:*defects[j])if(!(w.first&m))antichain(supports[j],w.second);
                    if(supports[j].empty()){ok=false;break;}
                }
                if(!ok)continue;
                for(auto w:orig.w){
                    M u=w.first&m;
                    if(u && !(u&(u-1)))
                        antichain(supports[3+__builtin_popcountll(m&(u-1))],w.second);
                }
                // Enumerating completed rows outside this loop inverts the
                // superset enumeration: every union here is a subset of this row.
                vector<U> unions={0};
                for(auto& list:supports){
                    vector<U> next;
                    for(U u:unions)for(U v:list)
                        if(__builtin_popcount(u|v)<=10+d)antichain(next,u|v);
                    unions.swap(next);
                }
                if(unions.empty())continue;
                tick(2);
                A h=g;
                for(M q=m;q;q&=q-1){int i=__builtin_ctzll(q);cut(h,X[i],Y[i]);}
                assert(Find(h,-1,-1,true).w.empty());
                bool common=true;
                for(int x=0;x<17&&common;x++)for(int y=x+1;y<17&&common;y++)
                    if(!(h[x]>>y&1)){
                        int n=h[x]&h[y];bool found=false;
                        for(int i=n;i&&!found;i&=i-1){
                            int v=ix(i),n2=(i&(i-1))&h[v];
                            for(int j=n2;j&&!found;j&=j-1){
                                int u=ix(j),n3=(j&(j-1))&h[u];
                                for(int k=n3;k&&!found;k&=k-1)
                                    found=(h[ix(k)]&(k&(k-1)))!=0;
                            }
                        }
                        common=found;
                    }
                if(!common)continue;
                tick(3);
                vector<array<int,12>> cert;
                for(int x=0;x<17&&ok;x++)for(int y=x+1;y<17&&ok;y++)if(!(h[x]>>y&1)){
                    Find f(h,x,y,true);
                    if(f.w.empty()){ok=false;break;}
                    array<int,12> t{x,y};
                    copy(f.c,f.c+4,t.begin()+2);copy(f.p,f.p+6,t.begin()+6);
                    cert.push_back(t);
                }
                if(ok){
                    tick(4);
                    cout<<"COUNTEREXAMPLE rows "<<a<<" "<<b<<" "<<z<<" cuts";
                    for(M q=m;q;q&=q-1){int i=__builtin_ctzll(q);cout<<" "<<X[i]<<","<<Y[i];}
                    cout<<" edges "<<59-d+cost<<" nonedges "<<cert.size()<<endl;
                    for(auto t:cert){for(int v:t)cout<<v<<" ";cout<<'\n';}
                    return 0;
                }
            }
        }
    }
    cout<<"Row counts: total, all three seed repairs before cuts, also contains an original target, 12-14 repair with heavy center\n";
    for(int s=0;s<2;s++){
        cout<<(s?"8/5":"other");
        for(auto n:rowstat[s])cout<<" "<<n;
        cout<<"\n";
    }
    cout<<"Deletion counts (row orbit, labeled cuts): eligible for universal/used-edge filters, free+all cut repairs, also all three defect repairs, also all common K4s, saturated\n";
    for(int d=2;d<=4;d++){
        cout<<"d="<<d<<" cuts="<<ds[d].size();
        for(int j=0;j<5;j++)cout<<" "<<statc[d][j];
        cout<<"; 8/5:";
        for(int j=0;j<5;j++)cout<<" "<<slim[d][j];
        cout<<endl;
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p/'search.cpp').write_text(src)
    subprocess.run(['g++','-std=c++17','-O3',str(p/'search.cpp'),'-o',str(p/'search')],check=True)
    data = ''.join(' '.join(map(str,row))+'\n' for row in [*E,*rows])
    subprocess.run([str(p/'search')],input=data,text=True,check=True)
```
