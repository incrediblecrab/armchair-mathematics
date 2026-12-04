```python
from pathlib import Path
import subprocess, tempfile
from collections import Counter

# Test a possible all-orders explanation for the marked-core results:
# deleting the three outer edges leaves a 1-tough graph. In odd order,
# expose any interior vertex, then augment its matching to a flip cover.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using B=unsigned;using G=array<B,15>;
int lo(B x){return __builtin_ctz(x);} int wt(B x){return __builtin_popcount(x);}
void add(G&g,int a,int b){g[a]|=1u<<b;g[b]|=1u<<a;}
void del(G&g,int a,int b){g[a]^=1u<<b;g[b]^=1u<<a;}
string canon(const G&g,int n){
    int d[15],fr[15][15]={},op[15][15];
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
            int id[15]={},q[15],st[15],pr[15],end=1;
            q[0]=a;id[a]=1;st[a]=h;pr[a]=lo(c);string s;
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
        int cyc[15],k=0,v=lo(p[u]),last=lo(p[u]&p[v]);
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
struct Match{
    const G&g;vector<signed char> pick;
    Match(const G&h,int n):g(h),pick(1<<n,-2){}
    bool pm(B m){
        if(!m)return true;
        if(pick[m]!=-2)return pick[m]>=0;
        int u=lo(m);B r=m&(m-1);
        for(B q=g[u]&r;q;q&=q-1)if(pm(r^(q&-q))){
            pick[m]=lo(q);return true;
        }
        pick[m]=-1;return false;
    }
    G get(B m){
        assert(pm(m));G c{};
        while(m){
            int u=lo(m),v=pick[m];add(c,u,v);m^=(1u<<u)|(1u<<v);
        }
        return c;
    }
};
void verify(const G&g,const G&h,const G&c,int n){
    int sz=0;
    for(int i=0;i<n;i++){
        assert(c[i] && !(c[i]&~h[i]));sz+=wt(c[i]);
        for(B q=c[i];q;q&=q-1)assert(!(g[lo(q)]&c[i]));
    }
    assert(sz==2*((n+1)/2));
}
bool insertable(const G&g,const G&c,int u,int v){
    B opp=g[u]&g[v];
    return !((c[u]|c[v])&opp);
}
int main(){
    G g{};for(int i=0;i<4;i++){add(g,i,(i+1)%4);add(g,i,4);add(g,i,5);}
    vector<G> gs{g};
    long long markings=0,subsets=0,tight=0,even=0,odd=0,direct=0,swaps=0;
    for(int n=6;n<=14;n++){
        B full=(1u<<n)-1;
        vector<B> N(1<<n);
        for(const G&h:gs)for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(h[a]>>b&1)
            for(int c=b+1;c<n;c++)if((h[a]&h[b])>>c&1){
                B t=(1u<<a)|(1u<<b)|(1u<<c);++markings;
                G k=h;del(k,a,b);del(k,a,c);del(k,b,c);
                for(B x=1;x<=full;x++)N[x]=N[x&(x-1)]|k[lo(x)];
                for(B s=1;s<=full;s++){
                    ++subsets;
                    int allowed=wt(s);
                    if(allowed>n/2)continue;
                    B left=full^s;int comp=0;
                    while(left){
                        B part=left&-left;
                        for(;;){
                            B next=part|(N[part]&left);if(next==part)break;part=next;
                        }
                        left^=part;++comp;
                    }
                    if(comp>allowed){
                        cout<<"TOUGHNESS FAILURE n "<<n<<" T "<<t<<" S "<<s<<" rows";
                        for(int i=0;i<n;i++)cout<<" "<<h[i];cout<<endl;return 0;
                    }
                    tight+=(comp==allowed && comp>=2);
                }
                Match m(k,n);
                if(n%2==0){
                    verify(h,k,m.get(full),n);++even;continue;
                }
                for(int v=0;v<n;v++){
                    G sel=m.get(full^(1u<<v));++odd;
                    if(t>>v&1)continue;
                    bool ok=false;
                    for(B q=k[v];q;q&=q-1){
                        int w=lo(q);
                        if(insertable(h,sel,v,w)){add(sel,v,w);ok=true;++direct;break;}
                    }
                    if(!ok){
                        // x-y and z-w are two matched consecutive pairs on
                        // the link of v, with y-z an unmarked link edge.
                        for(B q=h[v];q&&!ok;q&=q-1){
                            int y=lo(q),x=lo(sel[y]);
                            assert(wt(sel[y])==1 && (h[v]>>x&1));
                            for(B r=k[y]&h[v]&~sel[y];r&&!ok;r&=r-1){
                                int z=lo(r),w=lo(sel[z]);
                                if(w==x || ((h[y]&h[z])>>w&1))continue;
                                del(sel,x,y);add(sel,v,x);add(sel,y,z);ok=true;++swaps;
                            }
                        }
                    }
                    assert(ok);verify(h,k,sel,n);
                }
            }
        if(n<14)gs=expand(gs,n);
    }
    cout<<"marked graphs "<<markings<<" nonempty vertex-deletion sets "<<subsets
        <<" violations 0; tight disconnecting sets "<<tight<<endl;
    cout<<"even perfect matchings verified "<<even<<"; odd vertex exposures verified "<<odd
        <<"; interior exposures requiring direct augmentation / exchange "<<direct<<" "<<swaps<<endl;
}
'''
with tempfile.TemporaryDirectory(dir=".") as name:
    p=Path(name).resolve()
    (p/"tough.cpp").write_text(src)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(p/"tough.cpp"),"-o",str(p/"study")],check=True)
    subprocess.run([str(p/"study")],check=True)

# Explicit failure of the *disk cover*, not of Conjecture 1.4.
# On the 15-rim wheel all spokes are mandatory. With hub color 3, every
# rim color avoids 3; count via the original open-neighborhood conditions.
k=15
total=proper=0
for a in range(3):
    for b in range(3):
        states=Counter({(a,b,(1<<a)|(1<<b),a!=b):1})
        for i in range(2,k):
            nxt=Counter()
            for (p,q,used,pr),mult in states.items():
                for r in range(3):
                    if len({p,r,3})==3:
                        nxt[q,r,used|1<<r,pr and q!=r]+=mult
            states=nxt
        for (p,q,used,pr),mult in states.items():
            if used.bit_count()==3 and len({p,a,3})==len({q,b,3})==3:
                total+=4*mult
                proper+=4*mult*(pr and q!=a)
w=[i%3 for i in range(k)]+[3]
nb=[[(i-1)%k,(i+1)%k,k] for i in range(k)]+[list(range(k))]
deficit=sum(max(0,min(3,len(row))-len({w[j] for j in row})) for row in nb)
print("W16: successful unrestricted maps",total,"proper among them",proper,
      "witness","".join(map(str,w)),"deficit",deficit)
```
