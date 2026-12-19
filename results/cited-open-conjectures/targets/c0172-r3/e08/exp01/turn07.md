```python
from pathlib import Path
import tempfile, subprocess

# Test the remaining chorded roots via their chordless pieces. Mark a seam
# edge by requiring its incident triangle rainbow but exempting ONLY the
# seam endpoints. When sewing pieces, match the seam colors and make the
# two opposite colors different. Both seam endpoints then meet demand.
# The same test includes arbitrary bounded-face insertion masks.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using B=unsigned;using G=array<B,17>;using D=array<B,4>;
int lo(B x){return __builtin_ctz(x);} int wt(B x){return __builtin_popcount(x);}
void add(G&g,int a,int b){g[a]|=1u<<b;g[b]|=1u<<a;}
void del(G&g,int a,int b){g[a]^=1u<<b;g[b]^=1u<<a;}
string canon(const G&g,int n){
    int d[17],fr[17][17]={},op[17][17];
    for(int u=0;u<n;u++)d[u]=wt(g[u]);
    for(int u=0;u<n;u++)for(B q=g[u];q;q&=q-1){
        int v=lo(q);B z=g[u]&g[v];assert(wt(z)==2);
        op[u][v]=lo(z)^lo(z&(z-1));++fr[d[u]][d[v]];
    }
    int best=9999,du=0,dv=0;
    for(int i=4;i<n;i++)for(int j=4;j<n;j++)
        if(fr[i][j]&&fr[i][j]<best)best=fr[i][j],du=i,dv=j;
    string out;
    for(int a=0;a<n;a++)if(d[a]==du)for(B b=g[a];b;b&=b-1){
        int h=lo(b);if(d[h]!=dv)continue;
        for(B c=g[a]&g[h];c;c&=c-1){
            int id[17]={},q[17],st[17],pr[17],end=1;
            q[0]=a;id[a]=1;st[a]=h;pr[a]=lo(c);string s;s.reserve(7*n);
            for(int j=0;j<end;j++){
                int u=q[j],v=st[u],p=pr[u];
                do{
                    if(!id[v]){
                        q[end++]=v;id[v]=end;st[v]=u;pr[v]=op[u][v]^p;
                    }
                    s.push_back(char(id[v]));int w=op[u][v]^p;p=v;v=w;
                }while(v!=st[u]);s.push_back(0);
            }
            if(out.empty()||s<out)out=move(s);
        }
    }
    return out;
}
vector<G> expand(const vector<G>&gs,int n){
    unordered_set<string> seen;vector<G> next;
    for(const G&p:gs)for(int u=0;u<n;u++){
        int cyc[17],k=0,v=lo(p[u]),last=lo(p[u]&p[v]);
        do{cyc[k++]=v;int w=lo((p[u]&p[v])&~(1u<<last));last=v;v=w;}while(v!=cyc[0]);
        for(int i=0;i<k;i++)for(int j=i+2;j<k;j++){
            if(!i&&j==k-1)continue;
            G h=p;
            for(int l=i+1;l<j;l++){del(h,u,cyc[l]);add(h,n,cyc[l]);}
            add(h,u,n);add(h,n,cyc[i]);add(h,n,cyc[j]);
            if(seen.insert(canon(h,n+1)).second)next.push_back(h);
        }
    }
    return next;
}
struct Disk{
    B V,full,fac[30],help[17]={},nb[17],ineq[17],req,failed=0,brim=0;
    int nf=0;D sol{};vector<B> done;
    Disk(const G&g,int n,int p){
        V=((1u<<n)-1)^(1u<<p);
        for(int i=0;i<n;i++)nb[i]=g[i]&V;
        for(int i=0;i<n;i++)if(i!=p)for(int j=i+1;j<n;j++)if((nb[i]>>j)&1)
            for(int k=j+1;k<n;k++)if(((nb[i]&nb[j])>>k)&1){
                B t=fac[nf]=(1u<<i)|(1u<<j)|(1u<<k),boundary=t&g[p];
                assert(wt(boundary)<3);
                // If this boundary face is active only as a seam, its interior
                // third corner gets no new neighbor, unlike a face insertion.
                B eligible=t;
                if(wt(boundary)==2){eligible=boundary;brim|=1u<<nf;}
                for(B q=eligible;q;q&=q-1)help[lo(q)]|=1u<<nf;
                ++nf;
            }
        assert(wt(brim)==wt(g[p]) && nf==2*n-4-wt(g[p]));
        full=(1u<<nf)-1;
    }
    void clique(B t){for(B q=t;q;q&=q-1)ineq[lo(q)]|=t^(q&-q);}
    bool rec(D d,D sent){
        for(;;){
            if((d[0]|d[1]|d[2]|d[3])!=V)return false;
            bool change=false;
            for(int c=0;c<4;c++){
                B z=d[c]&~(d[c^1]|d[c^2]|d[c^3]|sent[c]),cuts=0;sent[c]|=z;
                for(;z;z&=z-1)cuts|=ineq[lo(z)];
                if(cuts&d[c]){d[c]&=~cuts;change=true;}
            }
            if(change)continue;
            for(int c=0;c<4;c++)for(int h=c+1;h<4;h++){
                B poss=d[c]|d[h],must=0;
                for(B q=req;q;q&=q-1){
                    B z=nb[lo(q)]&poss;if(!z)return false;
                    if(!(z&(z-1)))must|=z;
                }
                for(int j=0;j<4;j++)if(j!=c&&j!=h&&(must&d[j])){d[j]&=~must;change=true;}
            }
            if(!change)break;
        }
        B free=V&~(sent[0]|sent[1]|sent[2]|sent[3]);
        if(!free){sol=d;return true;}
        int best=999,v=-1;
        for(B q=free;q;q&=q-1){
            int i=lo(q);B b=1u<<i;
            int k=!!(b&d[0])+!!(b&d[1])+!!(b&d[2])+!!(b&d[3]);
            int score=24*k-wt(ineq[i]&free);if(score<best)best=score,v=i;
        }
        B b=1u<<v;
        for(int c=0;c<4;c++)if(d[c]&b){
            D next=d;for(int j=0;j<4;j++)if(c!=j)next[j]&=~b;
            if(rec(next,sent))return true;
        }
        return false;
    }
    B bad()const{
        B ans=0;
        for(B q=V;q;q&=q-1){
            int i=lo(q),k=0;for(B cl:sol)k+=!!(nb[i]&cl);
            if(k<min(wt(nb[i]),3))ans|=1u<<i;
        }
        return ans;
    }
    bool solve(B mask,B demand){
        req=demand;fill(ineq,ineq+17,0u);B anchor=0;
        for(B q=mask;q;q&=q-1){anchor=fac[lo(q)];clique(anchor);}
        for(B q=demand;q;q&=q-1){
            int i=lo(q);assert(wt(nb[i])>=3);
            if(wt(nb[i])==3){clique(nb[i]);if(!anchor)anchor=nb[i];}
        }
        if(!anchor)anchor=V&-V;
        D d={V,V,V,V};
        for(int c=0;anchor;c++,anchor&=anchor-1)
            for(int j=0;j<4;j++)if(j!=c)d[j]&=~(anchor&-anchor);
        if(!rec(d,{}))return false;
        for(B q=V;q;q&=q-1){
            int k=0;for(B cl:sol)k+=!!(cl&(q&-q));assert(k==1);
        }
        for(B q=mask;q;q&=q-1)for(B cl:sol)assert(wt(cl&fac[lo(q)])<=1);
        assert(!(bad()&demand));return true;
    }
    bool family(B mask){
        if(find(done.begin(),done.end(),mask)!=done.end())return true;
        if(!solve(mask,V)){
            B must=0;
            for(B q=V;q;q&=q-1)if(!(help[lo(q)]&mask))must|=q&-q;
            if(!solve(mask,must)){failed=mask;return false;}
            B def=bad();
            for(B q=def;q;q&=q-1){
                B sub=mask&~help[lo(q)];assert(sub!=mask);
                if(!family(sub))return false;
            }
        }
        done.push_back(mask);return true;
    }
};
int main(){
    G g{};for(int i=0;i<4;i++){add(g,i,(i+1)%4);add(g,i,4);add(g,i,5);}
    vector<G> gs{g};
    auto start=chrono::steady_clock::now();
    for(int n=6;n<=17;n++){
        long long ok=0,fail=0,nodes=0,pairs=0,single=0;
        int idx=0;
        for(const G&h:gs){
            for(int p=0;p<n;p++){
                Disk d(h,n,p);
                if(d.family(d.full)){
                    ++ok;nodes+=d.done.size();single+=(d.done.size()==1);
                    pairs+=1LL<<(d.nf+wt(h[p]));
                }else{
                    if(fail==0){
                        cout<<"FIRST LOCAL FAILURE side="<<n-1<<" pole="<<p<<" rows";
                        for(int i=0;i<n;i++)cout<<" "<<h[i];
                        cout<<"; selected seam endpoint masks";
                        for(B q=d.failed&d.brim;q;q&=q-1)cout<<" "<<(d.fac[lo(q)]&h[p]);
                        cout<<"; inserted interior faces";
                        for(B q=d.failed&~d.brim;q;q&=q-1)cout<<" "<<d.fac[lo(q)];
                        cout<<endl;
                    }
                    ++fail;
                }
            }
            ++idx;
            if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>263){
                cout<<"prefix "<<idx<<"/"<<gs.size()<<" at order "<<n-1<<" passes "<<ok<<" interface failures "<<fail<<" nodes "<<nodes<<endl;return 0;
            }
        }
        cout<<"order "<<n-1<<" marked deletions passed "<<ok<<" local failures "<<fail<<" single "<<single<<" nodes on passes "<<nodes<<" raw (insertion mask,seam set) pairs certified "<<pairs<<endl;
        if(n<17)gs=expand(gs,n);
    }
}
'''
with tempfile.TemporaryDirectory(dir=".") as name:
    p=Path(name).resolve()
    (p/"seams.cpp").write_text(src)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(p/"seams.cpp"),"-o",str(p/"study")],check=True)
    subprocess.run([str(p/"study")],check=True)
```
