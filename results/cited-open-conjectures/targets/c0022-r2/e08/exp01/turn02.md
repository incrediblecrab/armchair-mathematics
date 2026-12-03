```python
# Screen a superset of the census: all intersection arrays compatible with
# at least one of its Euler parameters. No group identification is needed
# for a negative result if every array in the superset loses the sign test.
import subprocess, tempfile, pathlib, collections, time, zlib, base64

src = r'''
#include <algorithm>
#include <cstdio>
#include <cstdlib>
using namespace std;
constexpr int H=64;
int k,limitN,ok[1201],b[H+2],c[H+2],a[H+2],K[H+2];
int V[3*H+2][H+1][H+1];
long long nodes,front,complete;
int deepest;

// V(i,j,h)=k_h p^h_{ij}, symmetric in all three indices by
// counting ordered triangles. Only its perimeter and two short sides are stored.
inline int val(int i,int j,int h,int depth){
    if(i<0||h<0||j>depth||h>depth) return 0;
    if(j>h) swap(j,h);
    if(i+j<h) return 0;
    if(i==0) return j==h?K[h]:0;
    return V[i+j+h][i][j];
}
bool perimeter(int p,int depth,int n){
    for(int i=1;3*i<=p;++i)
      for(int j=max({i,p-i-depth,(p+1)/2-i});2*j<=p-i;++j){
        int h=p-i-j;
        // Multiply the distance-polynomial recurrence (5) by k_h.
        int x=b[h-1]*val(i-1,j,h-1,depth)
             +(a[h]-a[i-1])*val(i-1,j,h,depth);
        if(h<depth) x+=c[h+1]*val(i-1,j,h+1,depth);
        if(i>=2) x-=b[i-2]*val(i-2,j,h,depth);
        if(x<0 || x%c[i]) return false;
        int v=x/c[i];
        if(v%K[i]||v%K[j]||v%K[h]) return false;
        if(v>min({K[i]*K[j],K[j]*K[h],K[h]*K[i]})) return false;
        if((i==j||j==h)&&(v&1)) return false;
        if(n && i==h && (1LL*n*v)%6) return false;
        V[p][i][j]=v;
      }
    return true;
}
void dfs(int h,int used){
    ++nodes; deepest=max(deepest,h);
    int numerator=K[h-1]*b[h-1];
    for(c[h]=max(1,c[h-1]);c[h]<=k;++c[h]){
        if(h==1 && c[h]!=1) break;
        if(numerator%c[h]) continue;
        K[h]=numerator/c[h];
        int n=used+K[h];
        if(n>limitN) continue;
        if(h>=2 && a[1]>b[h-1]+c[h]-2) continue;
        bool possible=true;
        for(int t=0;t<h;++t) if(b[t]<c[h-t]) possible=false;
        if(!possible) continue;
        for(b[h]=0;b[h]<=min(b[h-1],k-c[h]);++b[h]){
            bool last=b[h]==0;
            if(last && (h<5||!ok[n])) continue;
            if(!last && (n==limitN||K[h]<k)) continue;
            a[h]=k-b[h]-c[h];
            if(a[h]>=K[h] || (a[h]*K[h])%2) continue;
            if(!perimeter(2*h,h,0)||!perimeter(2*h+1,h,0)) continue;
            if(last){
                for(int p=2*h+2;p<=3*h && possible;++p)
                    possible=perimeter(p,h,n);
                if(possible){
                    // Include parity/divisibility constraints from perimeters
                    // that were constructed before the total order was known.
                    for(int t=1;t<=h;++t){
                        if((n*K[t])%2 || (1LL*n*val(t,t,t,h))%6)
                            possible=false;
                    }
                }
                if(possible){
                    ++complete;
                    printf("A %d %d",n,h);
                    for(int t=0;t<h;++t) printf(" %d",b[t]);
                    for(int t=1;t<=h;++t) printf(" %d",c[t]);
                    puts("");
                }
                possible=true;
            }else if(h==H){
                ++front;
            }else dfs(h+1,n);
        }
    }
}
int main(int argc,char**argv){
    k=atoi(argv[1]);
    for(int n=k+1;n<=1200;++n){
        int darts=n*k;
        if(darts%2) continue;
        for(int g=2;g<=101;++g){
            int faces=2-2*g-n+darts/2;
            if(faces>0 && darts%faces==0 && darts/faces>=3){
                ok[n]=1; limitN=n; break;
            }
        }
    }
    K[0]=1;b[0]=k;dfs(1,1);
    printf("Z %d %lld %d %lld %lld\n",k,nodes,deepest,front,complete);
}
'''
arrays=[]
with tempfile.TemporaryDirectory() as tmp:
    p=pathlib.Path(tmp)
    (p/"screen.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"screen.cpp"),"-o",str(p/"screen")],check=True)
    for k in range(5,13):
        t=time.monotonic()
        try:
            out=subprocess.run([str(p/"screen"),str(k)],check=True,capture_output=True,timeout=23).stdout
        except subprocess.TimeoutExpired:
            print("TIMEOUT",k,flush=True)
            continue
        lines=out.decode().splitlines()
        print("k, nodes, deepest, truncated prefixes, arrays:",lines[-1], "seconds",round(time.monotonic()-t,2),flush=True)
        for s in lines[:-1]:
            n,d,*bc=map(int,s.split()[1:])
            assert len(bc)==2*d and bc[0]==k
            arrays.append((n,tuple(bc[:d]),tuple(bc[d:])))
print("diameters:",sorted(collections.Counter(len(b) for _,b,c in arrays).items()))
raw=repr(arrays).encode()
data=base64.b85encode(zlib.compress(raw,9)).decode()
print("compressed bytes",len(data))
if len(data)<=22000:
    print("ARRAYS",data)
else:
    print("first arrays",arrays[:10])
```
