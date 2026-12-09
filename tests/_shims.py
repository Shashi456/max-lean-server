"""Optional dependency shims for running unit/E2E tests in minimal Python environments."""

from __future__ import annotations

from pathlib import Path
import sys
import types
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent


def bootstrap_paths_and_shims() -> None:
    for p in (str(REPO_ROOT), str(REPO_ROOT / "client"), str(REPO_ROOT / "server")):
        if p not in sys.path:
            sys.path.insert(0, p)

    try:
        import colorama  # noqa: F401
    except ImportError:
        mod = types.ModuleType("colorama")

        class _Fore:
            RESET = WHITE = GREEN = YELLOW = RED = MAGENTA = CYAN = ""

        class _Style:
            RESET_ALL = BRIGHT = DIM = NORMAL = ""

        mod.Fore = _Fore  # type: ignore[attr-defined]
        mod.Style = _Style  # type: ignore[attr-defined]
        mod.init = lambda *a, **kw: None  # type: ignore[attr-defined]
        sys.modules["colorama"] = mod

    try:
        import tabulate  # noqa: F401
    except ImportError:
        mod = types.ModuleType("tabulate")
        mod.tabulate = lambda *a, **kw: ""  # type: ignore[attr-defined]
        sys.modules["tabulate"] = mod

    try:
        import tenacity  # noqa: F401
    except ImportError:
        mod = types.ModuleType("tenacity")
        mod.RetryError = Exception  # type: ignore[attr-defined]
        mod.retry = lambda *a, **kw: (lambda fn: fn)  # type: ignore[attr-defined]
        mod.before_sleep_log = lambda *a, **kw: None  # type: ignore[attr-defined]
        mod.retry_if_exception_type = lambda *a, **kw: None  # type: ignore[attr-defined]
        mod.stop_after_attempt = lambda *a, **kw: None  # type: ignore[attr-defined]
        mod.wait_exponential = lambda *a, **kw: None  # type: ignore[attr-defined]
        sys.modules["tenacity"] = mod

    try:
        import tqdm  # noqa: F401
    except ImportError:
        mod = types.ModuleType("tqdm")
        mod.tqdm = lambda x, *a, **kw: x  # type: ignore[attr-defined]
        sys.modules["tqdm"] = mod
        mod_a = types.ModuleType("tqdm.asyncio")
        mod_a.tqdm = mod.tqdm  # type: ignore[attr-defined]
        mod_a.tqdm_asyncio = mod.tqdm  # type: ignore[attr-defined]
        sys.modules["tqdm.asyncio"] = mod_a

    try:
        import loguru  # noqa: F401
    except ImportError:
        mod = types.ModuleType("loguru")

        class _DummyLogger:
            def remove(self, *a: Any, **kw: Any) -> None:
                pass

            def add(self, *a: Any, **kw: Any) -> int:
                return 0

            def info(self, *a: Any, **kw: Any) -> None:
                pass

            def warning(self, *a: Any, **kw: Any) -> None:
                pass

            def error(self, *a: Any, **kw: Any) -> None:
                pass

            def exception(self, *a: Any, **kw: Any) -> None:
                pass

            def debug(self, *a: Any, **kw: Any) -> None:
                pass

            def bind(self, **kw: Any) -> "_DummyLogger":
                return self

            def opt(self, **kw: Any) -> "_DummyLogger":
                return self

            def level(self, name: str) -> Any:
                return types.SimpleNamespace(name=name)

            def log(self, *a: Any, **kw: Any) -> None:
                pass

        mod.logger = _DummyLogger()  # type: ignore[attr-defined]
        sys.modules["loguru"] = mod

    try:
        import pydantic_settings  # noqa: F401
    except ImportError:
        try:
            from pydantic import BaseModel, ConfigDict

            mod = types.ModuleType("pydantic_settings")

            class BaseSettings(BaseModel):
                model_config = ConfigDict(extra="ignore")

            def SettingsConfigDict(**kw: Any) -> dict[str, Any]:
                return {"extra": "ignore"}

            mod.BaseSettings = BaseSettings  # type: ignore[attr-defined]
            mod.SettingsConfigDict = SettingsConfigDict  # type: ignore[attr-defined]
            sys.modules["pydantic_settings"] = mod
        except ImportError:
            pass
