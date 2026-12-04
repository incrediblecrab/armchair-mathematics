```python
import base64
import shutil
import subprocess
import tempfile
import zlib
from pathlib import Path

packed = """
eNqVWm1z2siW/u5fIWdrKTUIB4EhsUUzFd+kbt0ar28qE+9uFaVJCUk2Ar1FEhiDPb99n3O6BcKOb92djKFfT58+fV6e083Jf0SpH6+C0Bh78X1WRNU8mZw0GovCe2w2+PMiS7OjlsSr5kcNZRVEafWyKY5mzaYoK6si9I5WS7y8WU1XSVhEfrOpDI/ogmy48cP8RWMRpffNllWaFUFYhMGPF/PXoV9lxeRkVWKGkXpJWOaeHxqg6+jGK7nCZkbnPyrHUC233DLoH1q+S5aTkhZWK6P7NAwMf+4V1mBi9c8nNbWveiQIWDY1o2DkvnllbMSuCKtVkRo/fsxWUVxF6Y88y/1slVZxbG6E88yD4+yNwX61rcetswirL81ZlsXGTOyiO/N0Jioc3YNRgF6UhD/CosgK812Urr0i8tLqHU30VlWGzXtFJdVBX16WVegFjz/8OPOXl5dp9mAK5yTIVrMYYgp9c89JPSFYFV4VZelYDZqY/4JSl9cSZ7xLkzjA4a38yvgvL9+dGLTf1ArC+6l97u6erXRGBV0ppn23Ub07lJ0Tmm/S7BvLz9KyMr63KnGZmjcCVI07bJw6I9lzonG/nXbPnajTEXX7Au2L8cBZoI3GMx+erKaRO1241kyVzEXHFv85cC1/X+9T3aEZ4NRzp8S553Y6rpw5xbTnUtvMlT4qNld86rnTzRHNfD6h/5UKG8vw0VQqOv46acfeLIxLma7iOK8KwRsj9pRWPEi7x/9ZS7Df1EfSNWihfX4+Me5i7750GjLwaPA4dbxX+1fMsxDqjhId5bjvlE3BzKTaLCSzlaapprXtUYdKM1fUxWJaagE02+zuvpUFB1XdjrEbsaMtbR3azDM1SkmtzP90SSLdedbMKp+10GqRzcKyau4vxvx4vHTimmVW8SnPdaUiF7vOVyMKoDhRcHYXwYq6tnBo9k9SKCvnz8qLYmljjz2HDNuYre6mFz3F9U8crvScnL5moIIdYRj1HOsa0WBVigr
"""
# Continue the verbatim compressed generator from run 4. Check the splice
# independently: zlib checks the uncompressed payload before any compilation.
packed = packed[:packed.index("IIdYRj1HOsa0WBVigr")] + """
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
"""
src = zlib.decompress(base64.b64decode(packed)).decode()

def replace_once(a, b):
    global src
    assert src.count(a) == 1, a
    src = src.replace(a, b)

# The LP's upper-bound certificate is d*1[both] + sum(t_i 1[i]) <= -t[24].
# Every independent set of G also satisfies 1[x]+1[u]+1[v]-1 <= 1[both].
# Combine them, then independently maximize the resulting integer weights.
replace_once("return true;\n  }\n  int row=-1;", r'''
   if(num<den){
    long long weights[25];copy(t,t+24,weights);
    weights[u]+=d;weights[v]+=d;weights[24]=d;
    auto mwis=[&](auto&&self,U mask)->long long{
     if(!mask)return 0;
     int a=lo(mask);U rest=mask^bit(a);
     return max(self(self,rest),weights[a]+self(self,rest&~N[a]));
    };
    long long M=mwis(mwis,bit(25)-1),W=accumulate(weights,weights+25,0LL);
    ck(*min_element(weights,weights+25)>=0&&8*M<3*W);
    cout<<"VERIFIED STRICT "<<g6()<<" W "<<W<<" M "<<M<<" weights";
    for(auto z:weights)cout<<" "<<z;cout<<endl;
   }
   return true;
  }
  int row=-1;''')
replace_once('if(++unresolved<=5)cout<<"UNRESOLVED "', 'if(++unresolved<=40)cout<<"UNRESOLVED "')
replace_once("for(;i<int(L[n].size())&&sec()<265;i++)Gen(n,L[n][i]).run();", r'''
  for(;i<int(L[n].size())&&sec()<266;i++){
   Gen(n,L[n][i]).run();
   if(i%2000==1999)cout<<"checkpoint "<<n<<" "<<i+1<<" exact "<<done
                       <<" unresolved "<<unresolved<<" sec "<<sec()<<endl;
  }''')

with tempfile.TemporaryDirectory(prefix="ht25-middle-") as work:
    wd = Path(work)
    (wd / "c.cc").write_text(src)
    subprocess.run([shutil.which("c++") or "g++", "-O3", "-std=c++17",
                    "c.cc", "-o", "c"], cwd=wd, check=True)
    subprocess.run(["./c", "4", "5", "6", "7", "8", "11", "12", "13"],
                   cwd=wd, timeout=278, check=True)
```
