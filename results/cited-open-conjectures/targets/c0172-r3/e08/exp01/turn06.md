```python
from pathlib import Path
import tempfile, subprocess

# A disk with one boundary chord and no separating triangular filling splits
# into two chordless pieces. Avoid enumerating Cartesian products of masks:
# seek zero-deficit witnesses on both pieces with the shared edge bichromatic.
# Failure here is only an interface failure, not a positive unrestricted deficit.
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
using B=unsigned;using U=uint64_t;using G=array<B,16>;using D=array<B,4>;
int lo(B x){return __builtin_ctz(x);} int wt(B x){return __builtin_popcount(x);}
int lu(U x){return __builtin_ctzll(x);} int wc(U x){return __builtin_popcountll(x);}
void add(G&g,int a,int b){g[a]|=1u<<b;g[b]|=1u<<a;}
void del(G&g,int a,int b){g[a]^=1u<<b;g[b]^=1u<<a;}
string canon(const G&g,int n){
    int d[16],fr[16][16]={},op[16][16];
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
            int id[16]={},q[16],st[16],pr[16],end=1;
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
        int cyc[16],k=0,v=lo(p[u]),last=lo(p[u]&p[v]);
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
struct Sphere{
    U inc[16]={},ban[16]={},conf[42]={},edgefull;
    B ends[42],f[28];int nf=0;
    Sphere(const G&g,int n){
        int id[16][16]={},ne=0;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(g[i]>>j&1){
            int e=ne++;U b=U(1)<<e;id[i][j]=e;ends[e]=(1u<<i)|(1u<<j);
            inc[i]|=b;inc[j]|=b;
            for(B q=ends[e]|(g[i]&g[j]);q;q&=q-1)ban[lo(q)]|=b;
        }
        edgefull=(U(1)<<ne)-1;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(g[i]>>j&1)
            for(int k=j+1;k<n;k++)if((g[i]&g[j])>>k&1){
                f[nf++]=(1u<<i)|(1u<<j)|(1u<<k);
                U t=(U(1)<<id[i][j])|(U(1)<<id[i][k])|(U(1)<<id[j][k]);
                for(U q=t;q;q&=q-1)conf[lu(q)]|=t;
            }
        assert(ne==3*n-6&&nf==2*n-4);
    }
    bool cover(B need,U av){
        if(!need)return true;
        U ch=0;int best=99;
        for(B q=need;q;q&=q-1){
            U opts=inc[lo(q)]&av;int k=wc(opts);
            if(!k)return false;
            if(k<best)best=k,ch=opts;
        }
        for(;ch;ch&=ch-1){
            int e=lu(ch);if(cover(need&~ends[e],av&~conf[e]))return true;
        }
        return false;
    }
};
struct Disk{
    B V,full,fac[28],at[16]={},nb[16],ineq[16],req,mark=0,failed=0;
    int nf=0;D sol{};vector<B> done;
    Disk(const G&g,const Sphere&s,int n,int p){
        V=((1u<<n)-1)^(1u<<p);
        for(int i=0;i<n;i++)nb[i]=g[i]&V;
        for(int i=0;i<s.nf;i++)if(!(s.f[i]>>p&1)){
            B t=fac[nf]=s.f[i];
            for(B q=t;q;q&=q-1)at[lo(q)]|=1u<<nf;
            ++nf;
        }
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
        req=demand;fill(ineq,ineq+16,0u);clique(mark);
        B anchor=mark;
        for(B q=mask;q;q&=q-1){anchor=fac[lo(q)];clique(anchor);}
        for(B q=demand;q;q&=q-1){
            int i=lo(q);assert(wt(nb[i])>=3);
            if(wt(nb[i])==3){clique(nb[i]);if(wt(anchor)<3)anchor=nb[i];}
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
        for(B cl:sol)assert(wt(cl&mark)<=1);
        assert(!(bad()&demand));return true;
    }
    bool family(B mask){
        if(find(done.begin(),done.end(),mask)!=done.end())return true;
        if(!solve(mask,V)){
            B must=0;
            for(B q=V;q;q&=q-1)if(!(at[lo(q)]&mask))must|=q&-q;
            if(!solve(mask,must)){failed=mask;return false;}
            B def=bad();
            for(B q=def;q;q&=q-1)if(!family(mask&~at[lo(q)]))return false;
        }
        done.push_back(mask);return true;
    }
};
int main(){
    G g{};for(int i=0;i<4;i++){add(g,i,(i+1)%4);add(g,i,4);add(g,i,5);}
    vector<G> gs{g};
    cout<<"side order: raw edge markings / cover / all-mask single map / fallback families passed / interface failures / fallback mask nodes / marked side-mask pairs certified"<<endl;
    cout<<"3: triangle has 3 edge marks x 2 masks, all extend with distinct endpoints"<<endl;
    auto start=chrono::steady_clock::now();
    for(int n=6;n<=16;n++){
        long long raw=0,cover=0,single=0,passed=0,fail=0,nodes=0,pairs=0;
        int idx=0;
        for(const G&h:gs){
            Sphere s(h,n);
            for(int p=0;p<n;p++){
                int b=wt(h[p]);long long variants=1LL<<(s.nf-b);
                raw+=b;B vs=((1u<<n)-1)^(1u<<p);
                if(s.cover(vs,s.edgefull&~s.ban[p])){cover+=b;pairs+=b*variants;continue;}
                Disk d(h,s,n,p);
                if(d.solve(d.full,d.V)){single+=b;pairs+=b*variants;continue;}
                for(U q=s.ban[p]&~s.inc[p];q;q&=q-1){
                    d.mark=s.ends[lu(q)];d.done.clear();
                    if(d.family(d.full)){++passed;pairs+=variants;}
                    else{
                        if(fail<2){
                            cout<<"interface failure n="<<n-1<<" pole="<<p<<" edge mask="<<d.mark<<" rows";
                            for(int i=0;i<n;i++)cout<<" "<<h[i];
                            cout<<" selected triples";for(B a=d.failed;a;a&=a-1)cout<<" "<<d.fac[lo(a)];
                            cout<<endl;
                        }
                        ++fail;
                    }
                    nodes+=d.done.size();
                }
            }
            ++idx;
            if(!(idx%128)&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>263){
                cout<<"partial n="<<n-1<<" sphere prefix "<<idx<<"/"<<gs.size()<<": "
                    <<raw<<" "<<cover<<" "<<single<<" "<<passed<<" "<<fail<<" "<<nodes<<" "<<pairs<<endl;return 0;
            }
        }
        assert(raw==cover+single+passed+fail);
        cout<<n-1<<": "<<raw<<" "<<cover<<" "<<single<<" "<<passed<<" "<<fail<<" "<<nodes<<" "<<pairs<<endl;
        if(n<16)gs=expand(gs,n);
    }
}
'''
with tempfile.TemporaryDirectory(dir=".") as name:
    p=Path(name).resolve()
    (p/"onechord.cpp").write_text(src)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(p/"onechord.cpp"),"-o",str(p/"test")],check=True)
    subprocess.run([str(p/"test")],check=True)
```
