```python
import subprocess, tempfile
from pathlib import Path

# Switch the LR inner shape and content: use D/P and D/Q with content B.
# D must contain (d+1,d^(q-1),1). Write its first q rows as (d^q)+U
# and its remaining rows as V. Both U,V are nonempty and |U|+|V|=|B|+1.
# If V1<=d, the top and bottom never share a column. Otherwise len(U)=q
# and their overlap is s=V1-d <= U_last. Thus the finite loop in s below
# is exhaustive for fixed |B|, with NO bound on the original q or d.
src = r'''
#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using V=vector<int>;
using H=map<V,int>;
using LL=long long;
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
void pp(const V& a){cout<<"[";for(int x:a)cout<<x<<",";cout<<"]";}
struct LR {
    int nr,n,cap;
    V in,out,r,c,above,right,word,used,target,remaining;
    H spectrum;
    int hits=0;
    LR(V a,V b,V t={},int lim=3):nr(b.size()),n(t.empty()?int(b.size()):int(t.size())),
        cap(lim),in(a),out(b),used(n),target(t) {
        vector<V> id(nr,V(out[0]+1,-1));
        for(int i=0;i<nr;i++)for(int j=out[i];j>in[i];j--){
            int z=r.size();
            r.push_back(i);c.push_back(j);above.push_back(i?id[i-1][j]:-1);
            right.push_back(j<out[i]?z-1:-1);id[i][j]=z;
        }
        word.resize(r.size());
        if(!t.empty()){
            remaining=t;
            int k=int(r.size());
            if(!k || sum(t)!=k)return;
        }
        go(0);
    }
    static int sum(const V& x){int s=0;for(int a:x)s+=a;return s;}
    void go(int k){
        if(k==(int)r.size()){
            if(!target.empty()){++hits;return;}
            V a=used;while(!a.empty()&&!a.back())a.pop_back();
            int &v=spectrum[a];if(v<3)++v;
            return;
        }
        int lo=above[k]<0?0:word[above[k]]+1;
        int hi=right[k]<0?min(n-1,r[k]):min(n-1,word[right[k]]);
        for(int x=lo;x<=hi;x++){
            if(x && used[x]==used[x-1])break_or_continue_placeholder;
            if(!target.empty() && !remaining[x])continue;
            word[k]=x;++used[x];
            if(!target.empty())--remaining[x];
            go(k+1);
            if(!target.empty())++remaining[x];
            --used[x];
            if(!target.empty() && hits>=cap)return;
        }
    }
};
vector<vector<V>> parts(51);
void gen(int tot,int left,int mx,V& p){
    if(!left){parts[tot].push_back(p);return;}
    for(int x=min(mx,left);x>=1;x--){p.push_back(x);gen(tot,left-x,x,p);p.pop_back();}
}
struct Stats{LL uv[2]={},common[2]={},hit[2][2]={};};
void line(int b,const Stats& z,const char* tag){
    cout<<tag<<" |B|="<<b<<" cases(disjoint,overlap)="<<z.uv[0]<<","<<z.uv[1]
        <<" common-contents="<<z.common[0]<<","<<z.common[1]<<" hits(P:Q=1:2,2:1) disjoint="
        <<z.hit[0][0]<<","<<z.hit[0][1]<<" overlap="<<z.hit[1][0]<<","<<z.hit[1][1]
        <<" seconds="<<int(sec())<<endl;
}
void test(int b,const V& U,const V& Vv,int s, Stats& st){
    int q=U.size(),d=Vv[0]-s,i=s>0;
    ++st.uv[i];
    V D=U;for(auto& x:D)x+=d;
    D.insert(D.end(),Vv.begin(),Vv.end());
    V P(D.size()),Q(D.size());
    fill(P.begin(),P.begin()+q,d);Q=P;++P[0];++Q[q];
    H a=LR(P,D).spectrum, f=LR(Q,D).spectrum;
    V W=P,T=D;for(int j=0;j<int(D.size());j++){W[j]+=Q[j];T[j]*=2;}
    for(auto& [B,e]:a){
        auto it=f.find(B);if(it==f.end())continue;
        ++st.common[i];
        if(e+it->second!=3)continue;
        V two=B;for(int& x:two)x*=2;
        int L=LR(W,T,two).hits;
        if(L!=2){
            cout<<"EXCEPTION |B|="<<b<<" q,d="<<q<<","<<d<<" D=";pp(D);
            cout<<" B=";pp(B);cout<<" P=";pp(P);cout<<" Q=";pp(Q);
            cout<<" endpoints "<<e<<" "<<it->second<<" uncapped mixed "
                <<LR(W,T,two,2147483647).hits<<endl;exit(0);
        }
        ++st.hit[i][e-1];
    }
}
int main(){
    for(int b=1;b<=40;b++){
        V p;gen(b,b,b,p);
        Stats st;
        for(int u=1;u<=b;u++)for(const V& U:parts[u])for(const V& v:parts[b+1-u])
          for(int s=0;s<=min(U.back(),v[0]-1);s++){
            if(((st.uv[0]+st.uv[1])%64)==0 && sec()>245){line(b,st,"PARTIAL");return 0;}
            test(b,U,v,s,st);
          }
        line(b,st,"COMPLETE");
    }
}
'''.replace('break_or_continue_placeholder','continue')
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/'near.cpp').write_text(src)
    subprocess.run(['g++','-O3','-std=c++17',str(p/'near.cpp'),'-o',str(p/'near')],check=True)
    subprocess.run([str(p/'near')],check=True,timeout=275)
```
