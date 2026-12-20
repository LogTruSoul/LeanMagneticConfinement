# 磁约束聚变的 Lean 数学基础库

这套工具把磁流体静力平衡的微分方程和近轴计算联系起来。给出满足相应正则性的磁场、压强和 Boozer 圆盘坐标图后，可以逐层检查磁通与力平衡恒等式、磁轴几何、横向有限阶 Taylor 系数，以及环向傅里叶分量的相容性。

研究磁轴形变时，可以从 `MagneticGeometry` 区分形状变化和刚体运动。研究场强准对称性时，可以从 `NearAxis` 与 `FourierPerturbations` 提取有限阶模式方程。需要精确计算时，`ExactAlgebra` 提供商代数、良约化和约束最小化工具。各模块的输入条件和主要结论见[模块表](MODULES.md)。部分结果专门针对参考圆、非零曲率或指定的磁微分方程解，复用时应检查对应声明。

在安装 Git、Elan 和 Python 3.10 或更高版本后，进入本仓库运行 `python -B scripts/verify.py --fetch-cache`。只核对源码和已有公理记录可运行 `python -B scripts/check_release.py`。后者不调用 Lean。完整复验会重新核对 26 个出口的传递公理集合，并编译[示例](Examples.lean)。

本库只直接依赖 Mathlib。论文特定的共振多项式、见证数据和最终刚性结论在 GarrenBoozerRigidity 仓库中。导入入口统一使用 `MagneticConfinement`，正式声明沿用 `GarrenBoozer` 命名空间。

Hanxiao Zhang 完成了独立核验、修订稿和 Lean 4 形式化证明，并在修订中明确了指定倍频下界的附加假设，补充了总均方根估计。Hanxiao Zhang 与 Tailin Wu 为共同通讯作者。详见[贡献和授权说明](AUTHORS.md)。

本仓库的原创 Lean 证明与软件采用 [Apache-2.0](LICENSE)。论文和第三方材料沿用各自的授权条款。
