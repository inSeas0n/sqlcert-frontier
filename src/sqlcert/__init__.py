"""SQLCert v1.0.0 — Proof-Carrying U-Expression SQL Equivalence, Grain-Aware Fan-Out Guard
& Verified Rewrite Compiler.
"""

from __future__ import annotations

from sqlcert.eqsat_ai import AbstractFacts, OptimizeResult, ProofStep, RejectedRewrite, RewriteCert
from sqlcert.fanout_guard import FanoutCert, FanoutGuardResult, JoinEdgeAudit
from sqlcert.mcp_adapter import SQLCertMCPServer
from sqlcert.shim import (
    GuardExecutionRecord,
    SQLCertBlockedError,
    SQLCertConnection,
    SQLCertCursor,
    guard_fanout,
    optimize_certified,
    verify_certificate,
    verify_equivalence,
    wrap_connection,
)
from sqlcert.uexpr import (
    ColumnMeta,
    ForeignKey,
    FunctionalDependency,
    SchemaCatalog,
    TableSchema,
    Val3,
)
from sqlcert.verify import (
    FourWayParityReport,
    VectorParityRecord,
    verify_certificate_digest,
    verify_four_way_golden_vectors,
    verify_golden_vectors_digest,
)
from sqlcert.z3_equiv import CounterexampleDB, EquivCert, EquivResult

__version__ = "1.0.0"

__all__ = [
    "AbstractFacts",
    "ColumnMeta",
    "CounterexampleDB",
    "EquivCert",
    "EquivResult",
    "FanoutCert",
    "FanoutGuardResult",
    "ForeignKey",
    "FourWayParityReport",
    "FunctionalDependency",
    "GuardExecutionRecord",
    "JoinEdgeAudit",
    "OptimizeResult",
    "ProofStep",
    "RejectedRewrite",
    "RewriteCert",
    "SQLCertBlockedError",
    "SQLCertConnection",
    "SQLCertCursor",
    "SQLCertMCPServer",
    "SchemaCatalog",
    "TableSchema",
    "Val3",
    "VectorParityRecord",
    "__version__",
    "guard_fanout",
    "optimize_certified",
    "verify_certificate",
    "verify_certificate_digest",
    "verify_equivalence",
    "verify_four_way_golden_vectors",
    "verify_golden_vectors_digest",
    "wrap_connection",
]
