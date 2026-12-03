```python
import base64, lzma, shutil, subprocess, tempfile, time
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <vector>
using namespace std;
using Z=uint64_t; using I=uint32_t;
const Z M=(1ULL<<33)-1;
int pc(Z x){return __builtin_popcountll(x);}
int hi(Z x){return 63-__builtin_clzll(x);}
Z rot(Z x,int t){return ((x<<t)&M)|(x>>(33-t));}
Z remp(Z a,Z b){while(a && hi(a)>=hi(b))a^=b<<(hi(a)-hi(b));return a;}
Z divp(Z a,Z b){Z q=0;while(a){int k=hi(a)-hi(b);if(k<0)abort();q^=1ULL<<k;a^=b<<k;}return q;}
Z mulp(Z a,Z b){Z q=0;for(;b;b&=b-1)q^=a<<__builtin_ctzll(b);return q;}
vector<Z> polys[34];
void prep(){
    Z a=(1ULL<<33)|1;vector<Z> divs{1};
    for(int k=1;k<=16;k++)for(int j=(1<<k)|1;j<(2<<k);j+=2){
        if(remp(a,j))continue;
        a=divp(a,j);int n=divs.size();
        for(int i=0;i<n;i++)divs.push_back(mulp(divs[i],j));
    }
    if(a!=1)abort();
    for(Z q:divs)polys[33-hi(q)].push_back(q);
}
struct Graph{
    Z tab[512]{},v[100];int n=0,e=0,t=0;
    int slot(Z x){int k=(x*0x9e3779b97f4a7c15ULL)>>55;while(tab[k]&&tab[k]!=x)k=(k+1)&511;return k;}
    void ins(Z x){int k=slot(x);if(!tab[k]){tab[k]=x;v[n++]=x;}}
    bool good(int s){
        if(!s)return !n;
        bitset<100> adj[100];
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
            if(tab[slot(v[i]^v[j])]){
                if(s==1)return false;
                adj[i].set(j);e++;
            }
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(adj[i][j]){
            auto common=adj[i]&adj[j];int cnt=common.count();t+=cnt;
            if(cnt>1)for(int k=j+1;k<n;k++)if(common[k]&&(adj[k]&common).any())return false;
        }
        return true;
    }
};
struct Pattern{
    Z B,A[11],g[32]{};int b,jj[33],hh[33],nf=0,no=0,nd=0,nv=0,ne=0,nt=0;
    Pattern(Z x):B(x),b(pc(x)){
        int cnt[11]{},n=0;
        for(int i=0;i<33;i++)if(B>>i&1){
            jj[n]=i%11;hh[n++]=i%3;cnt[i%11]++;
        }
        for(int k:cnt){nf+=k==3;no+=k!=0;nd+=max(0,k-1);}
        for(int i=0;i<11;i++)A[i]=rot(B,3*i);
    }
    bool check(int s,bool cyc){
        int d=b+s;
        if(!cyc){
            Z p[33]{};
            for(int j=0;j<d;j++){
                Z x=g[j];
                while(x){int k=hi(x);if(!p[k]){p[k]=x;break;}x^=p[k];}
                if(!x)return false;
            }
        }
        Graph D;
        for(int i=0;i<(cyc?1:11);i++){
            Z piv[33]{},K[4]{};int nk=1;
            for(int j=0;j<d;j++){
                Z x=g[j],y=x&A[i];
                while(y){
                    int k=hi(y);
                    if(!piv[k]){piv[k]=x;break;}
                    x^=piv[k];y=x&A[i];
                }
                if(!y){
                    if(nk==1<<s)return false;
                    for(int z=0;z<nk;z++)K[nk+z]=K[z]^x;
                    nk*=2;
                }
            }
            if(nk!=1<<s)return false;
            for(int j=1;j<nk;j++)for(int t=0;t<33;t+=cyc?1:11)D.ins(rot(K[j],t));
        }
        if(!D.good(s))return false;
        nv=D.n;ne=D.e;nt=D.t;return true;
    }
};
struct Split{
    Pattern &P;int s,d,ws[12],nw=0,it=0;I state;
    Split(Pattern &p,int s,int salt):P(p),s(s),d(p.b+s){
        state=I(p.B)^I(p.B>>32)*0x9e3779b9u^I(s+7)*0xc2b2ae35u^I(salt)*0x85ebca6bu;
        if(!state)state=1;
        for(int w=1;w<=min(11,d/2);w++){
            int u=d-2*w;
            if(u<=11&&u>=p.nf&&u<=p.no+s&&2*w>=p.nd)ws[nw++]=w;
        }
    }
    I rnd(){state^=state<<13;state^=state>>17;return state^=state<<5;}
    bool attempt(){
        if(!nw)return false;
        int w=ws[it%nw],u=d-2*w;I m=(1u<<(2*w))-1,lo=m/3;
        I phase[11][3],U[11];
        for(int i=0;i<11;i++){
            I v=it%9==8 ? rnd()&m : 1+rnd()%m;
            if(it==0&&w==1)v=1;
            I a=v&lo,c=(v>>1)&lo,h=c|((a^c)<<1);
            phase[i][0]=v;phase[i][1]=h;phase[i][2]=v^h;
        }
        it++;
        I T[11][12]{};int len[11]{};
        for(int t=0;t<11;t++){
            I pw[22]{},py[22]{},pt[11]{};
            for(int z=0;z<P.b;z++){
                int i=(P.jj[z]+t)%11;
                I x=phase[i][P.hh[z]],y=1u<<i;
                while(x){
                    int k=hi(x);
                    if(!pw[k]){pw[k]=x;py[k]=y;break;}
                    x^=pw[k];y^=py[k];
                }
                if(!x){
                    if(len[t]==u)return false;
                    T[t][len[t]++]=y;
                    while(y){int k=hi(y);if(!pt[k]){pt[k]=y;break;}y^=pt[k];}
                    if(!y)return false;
                }
            }
        }
        for(int j=0;j<u;j++){
            I q=0;
            if(j+1==u){
                I eq[11]{};int rhs[11]{};
                for(int t=0;t<11;t++)if(len[t]){
                    I x=T[t][0];int y=1;
                    while(x){
                        int k=hi(x);
                        if(!eq[k]){eq[k]=x;rhs[k]=y;break;}
                        x^=eq[k];y^=rhs[k];
                    }
                    if(!x&&y)return false;
                }
                q=rnd()&2047;
                for(int k=0;k<11;k++)if(eq[k]&&__builtin_parity(q&eq[k])!=rhs[k])q^=1u<<k;
            }else{
                bool ok=false;
                for(int h=0;h<48&&!ok;h++){
                    q=1+rnd()%2047;ok=true;
                    for(int t=0;t<11&&ok;t++)if(len[t]==u-j){
                        bool nz=false;
                        for(int a=0;a<len[t];a++)if(__builtin_parity(q&T[t][a])){nz=true;break;}
                        if(!nz)ok=false;
                    }
                }
                if(!ok)return false;
            }
            U[j]=q;
            for(int t=0;t<11;t++){
                I pivot=0;int m=0;
                for(int a=0;a<len[t];a++){
                    I x=T[t][a];
                    if(__builtin_parity(x&q)){
                        if(!pivot){pivot=x;continue;}x^=pivot;
                    }
                    T[t][m++]=x;
                }
                len[t]=m;
            }
        }
        fill(P.g,P.g+d,0);
        for(int x=0;x<33;x++){
            I c=phase[x%11][x%3]<<u;
            for(int j=0;j<u;j++)c|=(U[j]>>(x%11)&1)<<j;
            for(;c;c&=c-1)P.g[__builtin_ctz(c)]|=1ULL<<x;
        }
        return P.check(s,false);
    }
};
int solve(Pattern &p,int salt){
    for(int s=0;s<3;s++)for(Z q:polys[p.b+s]){
        for(int j=0;j<p.b+s;j++)p.g[j]=q<<j;
        if(p.check(s,true))return s;
    }
    Split S[]={Split(p,0,salt),Split(p,1,salt),Split(p,2,salt)};
    int limits[][3]={{3,3,4},{30,16,16},{200,100,80},{1600,600,400}};
    for(auto &lim:limits)for(int s=0;s<3;s++)
        for(int h=0;h<lim[s];h++)if(S[s].attempt())return 3+s;
    return 6;
}
using Clock=chrono::steady_clock;
struct Driver{
    int b,skip,cap,salt,idx=0,n=0,c[7]{},G[110][11],sh[11],label[11],part[11],k=0;
    vector<array<int,11>> stab;
    vector<char> seen;Z digest=0;
    bool stopped=false,example[6]{};
    Clock::time_point end;
    Driver(int b,int skip,int cap,int sec,int salt):b(b),skip(skip),cap(cap),salt(salt),seen(1<<22,0){
        end=Clock::now()+chrono::seconds(sec);
        int z=0;
        for(int a=1;a<11;a++)for(int d=0;d<11;d++,z++)for(int i=0;i<11;i++)G[z][i]=(a*i+d)%11;
    }
    void emit(){
        if(idx++<skip)return;
        if(n==cap||((n&127)==0 && Clock::now()>end)){stopped=true;return;}
        int f[11];
        for(int i=0;i<11;i++)f[i]=sh[i]==3?7:0;
        for(int i=0;i<k;i++)f[part[i]]=(1<<label[i])^(sh[part[i]]==2?7:0);
        Z B=0;for(int x=0;x<33;x++)if(f[x%11]>>(x%3)&1)B|=1ULL<<x;
        Pattern p(B);int r=solve(p,salt);
        n++;c[r]++;
        if(r==6){if(c[r]<=100)cout<<"MISS "<<B<<"\n";return;}
        int s=r%3;
        digest=digest*0xc2b2ae3d27d4eb4fULL+B+r;
        for(int i=0;i<b+s;i++)digest=(digest^p.g[i])*0x9e3779b97f4a7c15ULL;
        if(!example[r]){
            example[r]=true;cout<<"EX "<<B<<" "<<r<<" "<<p.nv<<" "<<p.ne<<" "<<p.nt;
            for(int j=0;j<b+s;j++)cout<<" "<<p.g[j];
            cout<<"\n";
        }
    }
    void labs(int i,int colors){
        if(stopped)return;
        if(i==k){
            for(auto &g:stab){
                int colors[3]={-1,-1,-1},ncol=0;
                for(int j=0;j<k;j++){
                    int &a=colors[label[g[j]]];if(a<0)a=ncol++;
                    if(a!=label[j]){if(a<label[j])return;break;}
                }
            }
            emit();return;
        }
        for(int x=0;x<min(3,colors+1);x++){label[i]=x;labs(i+1,max(colors,x+1));}
    }
    void shapes(int i,int left,int one,int two,I code){
        if(stopped)return;
        if(i==11){
            if(!one||!two||seen[code])return;
            int pos[11];k=0;stab.clear();
            for(int j=0;j<11;j++)if(sh[j]==1||sh[j]==2){pos[j]=k;part[k++]=j;}
            for(int h=0;h<110;h++){
                I v=0;for(int j=0;j<11;j++)v|=sh[G[h][j]]<<(2*j);
                seen[v]=1;
                if(v==code&&h){
                    array<int,11> a{};
                    for(int j=0;j<k;j++)a[j]=pos[G[h][part[j]]];
                    stab.push_back(a);
                }
            }
            labs(0,0);return;
        }
        for(int j=max(0,left-3*(10-i));j<=min(3,left);j++){
            sh[i]=j;shapes(i+1,left-j,one+(j==1),two+(j==2),code|(I(j)<<(2*i)));
        }
    }
};
int main(int argc,char**argv){
    if(argc!=6)return 1;
    prep();Driver d(atoi(argv[1]),atoi(argv[2]),atoi(argv[3]),atoi(argv[4]),atoi(argv[5]));
    d.shapes(0,d.b,0,0,0);
    cout<<"RESULT "<<d.b<<" "<<d.skip<<" "<<d.n<<" "<<!d.stopped;
    for(int x:d.c)cout<<" "<<x;
    cout<<" "<<d.digest<<"\n";
}
'''
def verify(B,r,n,e,t,g):
    s=r%3
    def rank(rows):
        p={}
        for x in rows:
            while x and x.bit_length() in p:
                x ^= p[x.bit_length()]
            if x:
                p[x.bit_length()]=x
        return len(p)
    M=(1<<33)-1
    R=lambda x,t: ((x<<t)&M)|(x>>(33-t))
    assert rank(g)==len(g)==B.bit_count()+s
    assert rank(g+[R(x,11) for x in g])==len(g)
    D=set()
    for j in range(33):
        a=R(B,j)
        piv={}
        ker=[0]
        for x in g:
            while x&a and (x&a).bit_length() in piv:
                x^=piv[(x&a).bit_length()]
            if x&a:
                piv[(x&a).bit_length()]=x
            else:
                ker += [x^v for v in ker]
        assert len(ker)==1<<s
        D.update(ker)
    D.remove(0)
    A={x:{y for y in D if x<y and (x^y) in D} for x in D}
    assert (len(D),sum(map(len,A.values())))==(n,e)
    tri=0
    for x in D:
        for y in A[x]:
            common=A[x]&A[y]
            tri+=len(common)
            assert all(not(A[z]&common) for z in common)
    assert tri==t and (s==2 or e==0) and (s or n==0)

start=time.monotonic()
print("Portable standalone C++ driver, lzma/base64 (args: b, skip, cap, seconds, salt):",
      base64.b64encode(lzma.compress(src.encode(),preset=9)).decode(),flush=True)
expected={10:134523,11:286080,12:529630,13:860203,14:1232609,15:1563922}
with tempfile.TemporaryDirectory(prefix="mixed33-") as tmp:
    path=Path(tmp)
    (path/"x.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-DNDEBUG",
                    str(path/"x.cpp"),"-o",str(path/"x")],check=True)
    for b,count in expected.items():
        sec=int(243-(time.monotonic()-start))
        if sec<4:
            break
        res=subprocess.run([str(path/"x"),str(b),"0",str(count+1),str(sec),"33"],
                           check=True,text=True,capture_output=True,timeout=sec+20)
        examples=[]
        for line in res.stdout.splitlines():
            tag,*nums=line.split()
            nums=list(map(int,nums))
            if tag=="EX":
                verify(*nums[:5],nums[5:])
                examples.append(nums)
            elif tag=="RESULT":
                bb,skip,n,complete,*rest=nums
                assert bb==b and skip==0 and n==sum(rest[:7])
                if complete:
                    assert n==count
                print("b,skip,processed,complete,cyclic(s0,s1,s2),split(s0,s1,s2),miss,digest:",
                      *nums,"elapsed",round(time.monotonic()-start,1),flush=True)
            else:
                print(line,flush=True)
        if examples:
            print("Example directly rechecked on all 33 shifts (B,type,V,E,T,gens):",
                  max(examples,key=lambda a:a[1]),flush=True)
        if not complete:
            break
```
